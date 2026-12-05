"""Physical disk monitoring and a single heavyweight-job slot for the math project."""
import argparse
import contextlib
import ctypes
from ctypes import wintypes as W
import json
import msvcrt
import os
from pathlib import Path
import subprocess
import sys
import time
import psutil
from settings import DATA as HERE

POLICY=HERE/"resource-policy.json"
def read(path,default=None):
    try: return json.loads(path.read_text(encoding="utf-8-sig"))
    except (OSError,ValueError): return default
def save(path,obj):
    tmp=path.with_name(path.name+"."+str(os.getpid())+".tmp")
    tmp.write_text(json.dumps(obj,ensure_ascii=False),encoding="utf8")
    for attempt in range(5):
        try:
            os.replace(tmp,path)
            return
        except PermissionError:
            if attempt==4: raise
            time.sleep(.1)
@contextlib.contextmanager
def lock(path,blocking=True):
    with path.open("a+b") as f:
        while True:
            f.seek(0)
            try:
                msvcrt.locking(f.fileno(),msvcrt.LK_NBLCK,1)
                break
            except OSError:
                if not blocking: raise
                time.sleep(1)
        try: yield
        finally:
            f.seek(0)
            msvcrt.locking(f.fileno(),msvcrt.LK_UNLCK,1)
class PDH:
    def __init__(self,policy):
        self.lib=ctypes.WinDLL("pdh.dll")
        self.q=W.HANDLE()
        self.handles={}
        self.lib.PdhOpenQueryW.argtypes=[W.LPCWSTR,ctypes.c_size_t,ctypes.POINTER(W.HANDLE)]
        self.lib.PdhAddEnglishCounterW.argtypes=[W.HANDLE,W.LPCWSTR,ctypes.c_size_t,ctypes.POINTER(W.HANDLE)]
        self.lib.PdhCollectQueryData.argtypes=[W.HANDLE]
        self.lib.PdhGetFormattedCounterValue.argtypes=[W.HANDLE,W.DWORD,ctypes.POINTER(W.DWORD),ctypes.c_void_p]
        self.check(self.lib.PdhOpenQueryW(None,0,ctypes.byref(self.q)))
        for key,instance in policy['disks'].items():
            for label,counter in [('idle','% Idle Time'),('latency','Avg. Disk sec/Transfer'),('queue','Current Disk Queue Length')]:
                handle=W.HANDLE()
                self.check(self.lib.PdhAddEnglishCounterW(self.q,rf'\PhysicalDisk({instance})\{counter}',0,ctypes.byref(handle)))
                self.handles[key,label]=handle
        self.collect()
    @staticmethod
    def check(code):
        if code: raise OSError(f"PDH {code & 0xffffffff:08x}")
    def collect(self):
        self.check(self.lib.PdhCollectQueryData(self.q))
    def sample(self):
        class Value(ctypes.Structure):
            _fields_=[("status",W.DWORD),("value",ctypes.c_double)]
        self.collect()
        disks={}
        for (key,label),handle in self.handles.items():
            v=Value()
            self.check(self.lib.PdhGetFormattedCounterValue(handle,0x200,None,ctypes.byref(v)))
            if v.status not in (0,1): raise OSError(f"counter data {v.status}")
            disks.setdefault(key,{})[label]=v.value
        return {k:{"busy_pct":round(max(0,min(100,100-x['idle'])),1),"latency_ms":round(max(0,x['latency']*1000),2),"queue":round(x['queue'],1)} for k,x in disks.items()}
def load_ok(disks,cpu,policy):
    system=disks['system']
    research=disks['research']
    return (cpu<policy['cpu_limit'] and system['busy_pct']<policy['system_busy_limit']
            and system['latency_ms']<policy['system_latency_ms'] and system['queue']<policy['queue_limit']
            and research['busy_pct']<policy['research_busy_limit'] and research['latency_ms']<policy['latency_limit_ms'])
def monitor():
    try:
        with lock(HERE/"monitor.lock",False):
            policy=read(POLICY)
            pdh=PDH(policy)
            good=0
            psutil.cpu_percent()
            while True:
                time.sleep(5)
                try:
                    disks=pdh.sample()
                    cpu=psutil.cpu_percent()
                    ok=load_ok(disks,cpu,policy)
                    good=min(120,good+1) if ok else 0
                    row=dict(at=time.time(),pid=os.getpid(),disks=disks,cpu=cpu,good_samples=good,ready=good>=policy['quiet_samples'])
                except OSError as exc:
                    good=0
                    row=dict(at=time.time(),pid=os.getpid(),ready=False,error=str(exc))
                save(HERE/"disk.json",row)
    except OSError as exc:
        if getattr(exc,'errno',None) not in (13,36): raise
def ready():
    d=read(HERE/"disk.json",{}) or {}
    n=read(HERE/"network.json",{}) or {}
    now=time.time()
    return now-d.get('at',0)<25 and d.get('ready',False) and now-n.get('at',0)<45 and n.get('observed',False) and not n.get('paused',True)
def admit(tid):
    if not ready(): return 75
    p=read(POLICY)
    with lock(HERE/"admission.lock"):
        a=read(HERE/"admission.json",{}) or {}
        now=time.time()
        if now-a.get('last',0)<p['ramp_seconds'] or not ready(): return 75
        a.setdefault('events',[]).append({'id':tid,'at':now})
        a['events']=a['events'][-160:]
        a['last']=now
        save(HERE/"admission.json",a)
    return 0
def run(work,cmd):
    work=Path(work).resolve()
    workroot=(HERE/'work').resolve()
    if not work.is_relative_to(workroot): raise ValueError(f"work must be under {workroot}")
    work.mkdir(parents=True,exist_ok=True)
    scratch=work/'tmp'
    scratch.mkdir(exist_ok=True)
    with lock(HERE/"heavy.lock"):
        while not ready(): time.sleep(3)
        current=psutil.Process()
        allowed=current.cpu_affinity()
        current.cpu_affinity(allowed[-min(4,len(allowed)):])
        current.nice(psutil.BELOW_NORMAL_PRIORITY_CLASS)
        env=dict(os.environ,TEMP=str(scratch),TMP=str(scratch),TMPDIR=str(scratch),LEAN_NUM_THREADS="2",RAYON_NUM_THREADS="2",OMP_NUM_THREADS="2",OPENBLAS_NUM_THREADS="2")
        return subprocess.call(cmd,cwd=work,env=env,creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS)
if __name__=="__main__":
    parser=argparse.ArgumentParser()
    sub=parser.add_subparsers(dest='mode',required=True)
    for name in ('monitor','check'): sub.add_parser(name)
    sub.add_parser('admit').add_argument('tid')
    r=sub.add_parser('run');r.add_argument('work');r.add_argument('cmd',nargs=argparse.REMAINDER)
    args=parser.parse_args()
    HERE.mkdir(parents=True,exist_ok=True)
    if args.mode!="check" and not POLICY.is_file():
        parser.error("请先根据本机物理磁盘配置 resource-policy.json，见 README.md")
    if args.mode=='monitor': monitor()
    if args.mode=='check': sys.exit(0 if ready() else 75)
    if args.mode=='admit': sys.exit(admit(args.tid))
    if args.mode=='run':
        cmd=args.cmd[1:] if args.cmd[:1]==['--'] else args.cmd
        if not cmd: parser.error('missing command')
        sys.exit(run(args.work,cmd))
