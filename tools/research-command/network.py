"""Passive network governor for the math project; no probe traffic."""
import argparse
import ctypes
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import psutil
from settings import DATA as HERE

STATE=HERE/"network.json"
FLAGS=getattr(subprocess,"CREATE_NO_WINDOW",0)
def atomic(path,value):
    tmp=path.with_suffix(".tmp")
    tmp.write_text(json.dumps(value,ensure_ascii=False,indent=2),encoding="utf-8")
    os.replace(tmp,path)

def current():
    try:
        return json.loads(STATE.read_text(encoding="utf-8"))
    except (OSError,ValueError):
        return {}

def interfaces():
    cmd="Get-NetAdapter -Physical | Where-Object Status -eq 'Up' | Select-Object Name,TransmitLinkSpeed,ReceiveLinkSpeed | ConvertTo-Json -Compress"
    v=subprocess.run(["powershell.exe","-NoProfile","-Command","[Console]::OutputEncoding=[Text.UTF8Encoding]::new();"+cmd],capture_output=True,encoding="utf-8-sig",timeout=12,creationflags=FLAGS,check=True)
    data=json.loads(v.stdout or "[]")
    return {r["Name"]:(r["ReceiveLinkSpeed"],r["TransmitLinkSpeed"]) for r in (data if isinstance(data,list) else [data]) if min(r["ReceiveLinkSpeed"],r["TransmitLinkSpeed"])>0}

def tcp():
    sent=retry=0
    for family in (2,23):
        arr=(ctypes.c_uint32*15)()
        if ctypes.windll.iphlpapi.GetTcpStatisticsEx(ctypes.byref(arr),family)==0:
            sent+=arr[10]
            retry+=arr[11]
    return sent,retry

def decide(past,hot,cool,elapsed):
    paused=past.get("paused",False)
    high=(past.get("high_seconds",0)+elapsed) if hot else 0
    low=(past.get("low_seconds",0)+elapsed) if cool else 0
    if not paused and high>=45:
        paused=True
    elif paused and low>=90:
        paused=False
    return dict(paused=paused,high_seconds=round(min(high,3600),2),low_seconds=round(min(low,3600),2))

def wait_gate(once=False):
    announced=False
    while True:
        s=current()
        fresh=time.time()-s.get("at",0)<45 and s.get("observed",False)
        if fresh and not s["paused"]:
            return 0
        if once:
            return 75
        if not announced:
            print("等待项目网络恢复或重新取得网卡样本。",flush=True)
            announced=True
        time.sleep(5)

def run():
    import msvcrt
    HERE.mkdir(parents=True,exist_ok=True)
    lock=(HERE/"network.lock").open("a+b")
    lock.seek(0)
    try: msvcrt.locking(lock.fileno(),msvcrt.LK_NBLCK,1)
    except OSError: return
    past=current()
    prev=psutil.net_io_counters(pernic=True)
    oldtcp=tcp()
    stamp=time.monotonic()
    refreshed=-1000
    physical={}
    while True:
        try:
            if time.monotonic()-refreshed>=90:
                physical=interfaces()
                refreshed=time.monotonic()
            time.sleep(5)
            now=time.monotonic()
            dt=now-stamp
            cur=psutil.net_io_counters(pernic=True)
            newtcp=tcp()
            samples=[]
            for nic,(down,up) in physical.items():
                if nic not in prev or nic not in cur: continue
                recv=max(0,(cur[nic].bytes_recv-prev[nic].bytes_recv)*8/dt)
                sent=max(0,(cur[nic].bytes_sent-prev[nic].bytes_sent)*8/dt)
                samples.append(dict(name=nic,down_mbps=round(recv/1e6,3),up_mbps=round(sent/1e6,3),
                                    link_down_mbps=round(down/1e6),link_up_mbps=round(up/1e6),
                                    utilization=round(max(recv/down,sent/up),5)))
            out=newtcp[0]-oldtcp[0]
            loss=max(0,newtcp[1]-oldtcp[1])/out if out>=100 else 0
            if samples and dt<=20:
                util=max(x["utilization"] for x in samples)
                hot=util>=0.85 or loss>=0.05
                cool=util<0.60 and loss<0.02
                old_pause=past.get("paused",False)
                past.update(decide(past,hot,cool,dt))
                if past["paused"]!=old_pause:
                    event="pause" if past["paused"] else "resume"
                    past["last_change"]=event
                    with (HERE/"network-events.jsonl").open("a",encoding="utf-8") as f:
                        f.write(json.dumps({"at":time.time(),"event":event,"utilization":util,"retransmission":loss})+"\n")
                past.update(observed=True,interfaces=samples,retransmission=round(loss,5))
                past.pop("error",None)
            else:
                past.update(observed=False,high_seconds=0,low_seconds=0)
            stamp,prev,oldtcp=now,cur,newtcp
        except (OSError,ValueError,subprocess.SubprocessError) as exc:
            past.update(observed=False,high_seconds=0,low_seconds=0,error=str(exc)[:160])
            time.sleep(5)
        past.update(at=time.time(),pid=os.getpid())
        atomic(STATE,past)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("mode",choices=["monitor","wait","check"])
    args=parser.parse_args()
    if args.mode=="monitor":run()
    else: sys.exit(wait_gate(args.mode=="check"))
