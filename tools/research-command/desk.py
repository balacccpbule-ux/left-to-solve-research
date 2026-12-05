"""Local math research dashboard and event-driven chat titles."""
import argparse
import html
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import threading
import time
from datetime import datetime, timezone
from urllib.parse import urlsplit
from formal_receipt import expected_files, formal_channel, report_label
from settings import DATA as HERE, PROJECT as ROOT

DB = Path(os.getenv("CODEX_HOME", str(Path.home()/".codex"))) / "state_5.sqlite"
FLAGS = getattr(subprocess, "CREATE_NO_WINDOW", 0)
KNOWN = {"oeis-a334279":"A334279 四色坐标计数", "oeis-a392732":"A392732 三角数同余","oeis-a331404":"A331404 系数符号","mo-434911":"二进制递推的闭式","mo-485413":"随机投影乘积","oeis-a341920":"五边形三角剖分"}
def read(path, default):
    try:
        return json.loads(path.read_text(encoding="utf-8-sig"))
    except (OSError, ValueError):
        return default

def save(path, data):
    path.parent.mkdir(parents=True,exist_ok=True)
    tmp = path.with_suffix(path.suffix+".tmp")
    tmp.write_text(data if isinstance(data,str) else json.dumps(data,ensure_ascii=False,indent=2),encoding="utf-8")
    os.replace(tmp,path)

def rpc_title(exe,tid,title):
    proc=subprocess.Popen([exe,"app-server","--listen","stdio://"],stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                          stderr=subprocess.DEVNULL,encoding="utf-8",creationflags=FLAGS)
    timer=threading.Timer(14,proc.kill)
    timer.start()
    def rpc(i,method,params):
        proc.stdin.write(json.dumps(dict(id=i,method=method,params=params))+"\n")
        proc.stdin.flush()
        for line in proc.stdout:
            msg=json.loads(line)
            if msg.get("id")==i:
                if "error" in msg:
                    raise RuntimeError("app-server "+str(msg["error"].get("code","error")))
                return msg["result"]
        raise RuntimeError("app-server 断开")
    try:
        rpc(1,"initialize",{"clientInfo":{"name":"math_desk","version":"1.0"},"capabilities":{"experimentalApi":True}})
        proc.stdin.write('{"method":"initialized"}\n')
        proc.stdin.flush()
        rpc(2,"thread/name/set",{"threadId":tid,"name":title})
        if rpc(3,"thread/read",{"threadId":tid,"includeTurns":False})["thread"]["name"]!=title:
            raise RuntimeError("标题回读不一致")
    finally:
        timer.cancel()
        proc.stdin.close()
        proc.terminate()
        proc.wait(timeout=5)

def topic_phase(s, text):
    if s.get("problem")=="mo-434911" and re.search(r"(?:继续筛选|另选下一道|接下来筛选).{0,12}(?:整数序列|组合递推)",text):
        s.update(topic="组合递推",phase="另选新题",problem="")
    choice=re.search(r"(?:我(?:已|已经)?(?:选定了?|选了|锁定了?)|本轮选题为|本轮确定研究)[^。；\n]{0,55}?(?:\b(?:OEIS[ -]?)?(A\d{6})\b|\b((?:mo|mse|erdos)-\d+)\b)",text,re.I)
    if choice:
        card="oeis-"+choice[1].lower() if choice[1] else choice[2].lower()
        if card!=s.get("problem"):
            s.update(problem=card,topic=KNOWN.get(card,card.upper()),phase="数学推导")
    for pattern,phase in [
        (r"(?:正在|我正|接下来).{0,28}(?:核对发布回执|上传 GitHub|提交卡池|向卡池提交)","提交核验"),
        (r"(?:正在|我正|接下来|下一步).{0,31}(?:用 Lean|Lean 形式化|Lean 把|编译 Lean|形式化证明)","Lean 复核"),
        (r"(?:正在|我正|接下来).{0,36}(?:交叉核验|分别核验|交叉复算|独立验证|独立复核)","交叉核验")]:
        if re.search(pattern,text,re.S):
            s["phase"]=phase
            break

def scan(s, path, baseline):
    size=path.stat().st_size
    pos=s.get("offset",0)
    if size<pos:
        pos=0
    with path.open("rb") as f:
        f.seek(pos)
        for line in f:
            if not line.endswith(b"\n"):
                break
            pos+=len(line)
            try:
                d=json.loads(line)
            except ValueError:
                continue
            p=d.get("payload",{})
            typ=d.get("type")
            stamp=d.get("timestamp","")
            if typ=="event_msg":
                k=p.get("type")
                if k=="task_started":
                    s.update(run="进行中",turn=p.get("turn_id"),retries=0)
                elif k in ("task_complete","turn_aborted") and (not s.get("turn") or p.get("turn_id")==s["turn"]):
                    s["run"]="本轮结束" if k=="task_complete" else "已中断"
                if k in ("stream_error","error","warning") and stamp>baseline:
                    err=str(p.get("message") or p.get("error") or "")
                    m=re.search(r"(?:reconnect(?:ing)?|重新连接)\s*(\d+)\s*/\s*(\d+)",err,re.I)
                    if m:
                        s["retries"]=max(s.get("retries",0),int(m[1]))
                        if int(m[1])>=int(m[2]):
                            s["reconnect_alert"]=stamp
            if typ=="response_item" and p.get("type")=="message" and p.get("role")=="assistant" and stamp>baseline and not s.get("command"):
                msg=" ".join(v.get("text","") for v in p.get("content",[]) if isinstance(v,dict))
                topic_phase(s,msg)
            if stamp:
                s["activity"]=stamp
    s["offset"]=pos

def records():
    allrows={(r["member"],r["problem"]):r for r in read(HERE/"audited.json",[])}
    errors=[]
    for path in (HERE/"receipts").glob("*/*.json"):
        rec=read(path,None)
        if not isinstance(rec,dict):
            errors.append("回执格式待核对 "+path.name)
            continue
        key=(path.parent.name,str(rec.get("problem") or path.stem).lower())
        previous = allrows.get(key, {}).get("formal_submission")
        if previous and rec.get("formal_submission") and previous != rec["formal_submission"]:
            key = (*key, rec["formal_submission"])
        row=allrows.setdefault(key,{"member":key[0],"problem":key[1]})
        row["expected_files"] = expected_files(rec)
        entries = rec.get("formal_files", [])
        row["expected_sha256"] = {v["upstream_path"]:v["sha256"] for v in entries
                                  if isinstance(v,dict) and v.get("upstream_path") and v.get("sha256")} if isinstance(entries,list) else {}
        if rec.get("upstream_path") and rec.get("sha256"):
            row["expected_sha256"][rec["upstream_path"]] = rec["sha256"]
        for k in ("claim","verify","github","site","site_state","blocker","paper","upstream_report","formal_submission","verification_log"):
            if rec.get(k):
                row[k]=rec[k]
    return allrows,errors

def check_retries(states, baseline):
    log=DB.parent/"logs_2.sqlite"
    if not log.is_file():
        return
    start=int(datetime.fromisoformat(baseline.replace("Z","+00:00")).timestamp())
    with sqlite3.connect(log.as_uri()+"?mode=ro",uri=True,timeout=2) as db:
        for s in states:
            if s.get("command"):
                continue
            after=s.get("retry_cursor",start)
            for ts,body in db.execute("select ts,feedback_log_body from logs where thread_id=? and ts>=? and target='codex_core::responses_retry' and level='WARN' order by ts",(s["id"],after)):
                m=re.search(r'retries=(\d+) max_retries=(\d+)',body)
                if m:
                    actual,maximum=map(int,m.groups())
                    s["last_retry"]={"at":ts,"attempt":actual,"maximum":maximum,"capacity":"at capacity" in body}
                    if maximum>0 and actual>=maximum:
                        s["reconnect_alert"]=datetime.fromtimestamp(ts,timezone.utc).isoformat()
                s["retry_cursor"]=ts

def string(v):
    return v if isinstance(v,str) else json.dumps(v,ensure_ascii=False) if v else ""

def url(v):
    m=re.search(r'https://(?:github\.com|lefttosolve\.com)/[^\s<>\]\)"\x60]+',string(v))
    if not m:
        return ""
    val=m[0].rstrip(".,。；，")
    p=urlsplit(val)
    return val if not p.query and not p.username else ""

def tick(exe=None, chats=False):
    from board import render
    reg=read(HERE/"roster.json",{})
    state=read(HERE/"state.json",{})
    members={m["id"]:m for m in reg.get("members",[])}
    rows=[]
    if chats:
        if not DB.is_file():
            raise SystemExit("找不到本地 Codex 会话数据库。可省略 --chats 仅生成成果看板。")
        with sqlite3.connect(DB.as_uri()+"?mode=ro",uri=True,timeout=4) as db:
            db.row_factory=sqlite3.Row
            rows=db.execute("select id,name,title,rollout_path from threads where archived=0 and agent_path is null and coalesce(thread_source,'user') in ('user','agent_created_thread') and cwd in (?,?)",(str(ROOT),"\\\\?\\"+str(ROOT))).fetchall()
    recs,errors=records()
    remote=read(HERE/"remote-audit.json",{})
    audits=remote.get("labels",{})
    formal=remote.get("formal",{})
    panel=[] if chats else list(state.values())
    baseline=reg.get("baseline") or read(HERE/"baseline.json", None)
    if chats and not baseline:
        baseline=datetime.now(timezone.utc).isoformat()
        save(HERE/"baseline.json",json.dumps(baseline))
    for row in rows:
        tid=row["id"]
        if tid in reg.get("retired",[]):
            continue
        base=members.get(tid,{"id":tid,"topic":(row["name"] or row["title"] or "新研究").split("｜")[0][:23],"phase":"研读题目","problem":""})
        s=state.setdefault(tid,dict(base))
        if s.get("command"):
            s["phase"]=base["phase"]
        try:
            scan(s,Path(row["rollout_path"]),baseline)
        except OSError:
            errors.append(s["topic"]+" · 会话记录暂不可读")
        if s.get("problem")=="oeis-a265233":
            s["topic"]="三行平衡数组"
            if s["phase"]=="数学推导":
                s["phase"]="渐近修正"
        phase=s["phase"]
        if not s.get("command") and s.get("run") in ("本轮结束","已中断"):
            phase=s["run"]
            rec=recs.get((tid,(s.get("problem") or "").lower()),{})
            address = url(rec.get("formal_submission")) or url(rec.get("site"))
            label = report_label(rec.get("expected_files"), formal.get(address), rec.get("expected_sha256"))
            if phase=="本轮结束" and formal_channel(address) and label.startswith("已确认收件"):
                phase="投稿待审"
        title=s["topic"]+"｜"+phase
        display=row["name"] or row["title"]
        if exe and title!=display:
            try:
                rpc_title(exe,tid,title)
                display=title
            except (RuntimeError,OSError,subprocess.SubprocessError) as exc:
                errors.append(s["topic"]+" · 标题重试 "+str(exc)[:100])
        s["display"]=display
        panel.append(s)
    if chats:
        check_retries(panel,baseline)
    for s in panel:
        if s.get("reconnect_alert"):
            errors.append(s["topic"]+" · 重连已达最后一次，需接手续接并核对原会话")
    panel.sort(key=lambda s:(not s.get("command"),s["id"]))
    if chats:
        save(HERE/"state.json",state)
    save(HERE/"index.html",render(panel,recs,audits,errors,formal))
    return len(panel)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--watch",action="store_true")
    ap.add_argument("--chats",action="store_true",help="读取当前项目的本地 Codex 会话状态")
    ap.add_argument("--binary",help="为当前项目会话同步标题所用的 Codex 可执行文件")
    args=ap.parse_args()
    HERE.mkdir(parents=True,exist_ok=True)
    if args.watch:
        import msvcrt
        lock=(HERE/"watch.lock").open("a+b")
        lock.seek(0)
        try:
            msvcrt.locking(lock.fileno(),msvcrt.LK_NBLCK,1)
        except OSError:
            raise SystemExit("指挥系统已运行")
    audit_thread=None
    last_audit=0
    while True:
        network=read(HERE/"network.json",{})
        online=network.get("observed") and not network.get("paused") and time.time()-network.get("at",0)<45
        if args.watch and online and time.monotonic()-last_audit>300 and (not audit_thread or not audit_thread.is_alive()):
            from audit import update
            audit_thread=threading.Thread(target=update,daemon=True)
            audit_thread.start()
            last_audit=time.monotonic()
        try:
            count=tick(args.binary, args.chats or bool(args.binary))
            status={"pid":os.getpid(),"chats":count}
        except Exception as exc:
            if not args.watch:
                raise
            status={"pid":os.getpid(),"error":str(exc)[:250]}
        status["at"]=datetime.now(timezone.utc).isoformat()
        save(HERE/"health.json",status)
        if not args.watch:
            print(json.dumps(status))
            return
        time.sleep(15)
if __name__=="__main__":
    main()
