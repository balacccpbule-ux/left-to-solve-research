import html
from datetime import datetime
from desk import HERE,read,string,url
from formal_receipt import formal_channel, report_label
from settings import RESEARCH_REPO, TOOL_DIR
import time

def link(address,label):
    address=url(address)
    label=html.escape(label)
    return '<a href="'+html.escape(address,quote=True)+'">'+label+'</a>' if address else label

def render(rows,recs,audits,issues,formal=None):
    h=html.escape
    workers=[s for s in rows if not s.get("command")]
    jobs=[]
    owners={}
    for s in rows:
        p=s.get("problem") or ""
        if p:
            owners.setdefault(p,[]).append(s["topic"])
        jobs.append("<tr><td><b>"+h(s["display"] or "")+"</b></td><td>"+h(s.get("run","待同步"))+"</td><td>"+(link("https://lefttosolve.com/p/"+p,p) if p else "—")+"</td></tr>")
    for p,v in owners.items():
        if len(v)>1:
            issues.append(p+" 有重复选题")
    results=[]
    for r in recs.values():
        g=url(r.get("github"))
        site=url(r.get("formal_submission")) or url(r.get("upstream_report")) or url(r.get("site"))
        label=audits.get(site) or ("链接待核验" if site else "待正式回执")
        if formal_channel(site):
            evidence = (formal or {}).get(site, {})
            label = report_label(r.get("expected_files"), evidence, r.get("expected_sha256"))
            if evidence.get("checked_at"):
                label += "（" + datetime.fromisoformat(evidence["checked_at"]).astimezone().strftime("%m-%d %H:%M") + " 核对）"
        claim=string(r.get("claim"))[:400]
        verify=string(r.get("verify"))[:350]
        results.append("<tr><td><b>"+h(r["problem"])+"</b><br>"+h(claim)+"<details><summary>验证依据</summary>"+h(verify)+"</details></td><td>"+link(g,audits.get(g) or ("链接待核验" if g else "待回执"))+"</td><td>"+link(site,label)+"</td></tr>")
        if r.get("blocker") and not url(r["blocker"]):
            issues.append(r["problem"]+" · "+string(r["blocker"])[:180])
    css="body{font:16px/1.55 'Microsoft YaHei',sans-serif;color:#243f42;background:#f5f6f1;margin:4% auto;padding:0 3%;max-width:1140px}h1{font:600 34px Georgia,'Microsoft YaHei',serif}h2{margin:28px 0 8px;font-size:20px}small,summary{color:#4b625f}table{border-collapse:collapse;width:100%;background:white}th,td{text-align:left;vertical-align:top;padding:9px 14px;border-bottom:1px solid #dce5df}th{background:#e2ebe4}a{color:#146354}details{font-size:13px;margin-top:5px}summary{cursor:pointer}@media(max-width:640px){th,td{padding:6px;font-size:13px}}"
    stamp=datetime.now().astimezone().strftime("%Y-%m-%d %H:%M:%S")
    body="<h1>数学研究指挥</h1><small>"+stamp+" 更新 · "+str(len(workers))+" 个研究会话 · "+str(sum(s.get("run")=="进行中" for s in workers))+" 个进行中</small>"
    net=read(HERE/"network.json",{})
    if net.get("observed") and time.time()-net.get("at",0)<45:
        sample="；".join(f"{h(x['name'])} 下行 {x['down_mbps']:.2f} / 上行 {x['up_mbps']:.2f} Mbps，链路占用 {x['utilization']:.2%}" for x in net.get("interfaces",[]))
        body+="<p><b>"+("网络过载，等待恢复" if net.get("paused") else "网络可用")+"</b>　"+sample+"</p>"
    else:
        body+="<p>等待有效网络样本</p>"
    body+="<h2>会话进展</h2><table><tr><th>侧栏标题</th><th>运行状态</th><th>题号</th></tr>"+"".join(jobs)+"</table>"
    guide=html.escape((TOOL_DIR/"值班说明.md").as_uri(),quote=True)
    body+=f'<h2>成果与公开回执</h2><p><a href="{guide}">选题查重、即时投稿与收件规则</a></p><table><tr><th>结论与验证范围</th><th>项目 GitHub</th><th>Left to Solve 渠道</th></tr>'+"".join(results)+"</table>"
    if issues:
        body+="<h2>需要指挥处理</h2><ul>"+"".join("<li>"+h(x)+"</li>" for x in issues)+"</ul>"
    closed=read(HERE/"roster.json",{}).get("dispatch")=="closed"
    if closed:
        body+="<p>本批已收尾。成果与上游投稿入口见"+link("https://github.com/"+RESEARCH_REPO,"研究仓库首页")+"。</p>"
    else:
        body+="<small>优先发布已核验的 Lean 成果，英文稿与可编辑源稿在研究仓库归档。</small>"
    refresh='' if closed else '<meta http-equiv="refresh" content="15">'
    return '<!doctype html><html lang="zh"><meta charset="utf-8">'+refresh+'<meta name="viewport" content="width=device-width"><title>数学研究指挥</title><style>'+css+"</style><main>"+body+"</main></html>"
