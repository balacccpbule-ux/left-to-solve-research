"""Read-only verification of research files and upstream submissions."""
import json,re,subprocess,time
import argparse
from concurrent.futures import ThreadPoolExecutor
from urllib.parse import quote, unquote, urlsplit
from desk import HERE,FLAGS,read,save,records,url
from formal_receipt import PR, formal_channel, report_label, snapshot
from settings import HANDLE, RESEARCH_REPO

def api(path,query):
    p=subprocess.run(["gh","api",path,"--jq",query],capture_output=True,encoding="utf-8",errors="replace",timeout=18,creationflags=FLAGS)
    if p.returncode: return None
    return p.stdout.strip()

def check(pair):
    address,problems=pair
    host=urlsplit(address).hostname
    parts=unquote(urlsplit(address).path).strip("/").split("/")
    if host!="github.com":
        return address,"卡片链接；待正式投稿回执"
    if len(parts)<4: return address,"仓库链接；待文件回执"
    owner,repo,kind,ref,*path=parts
    if (owner + "/" + repo).lower() == RESEARCH_REPO.lower():
        if kind not in ("tree","blob","commit"): return address,"链接待核对"
        if kind=="commit":
            got=api("repos/"+owner+"/"+repo+"/commits/"+quote(ref,safe=""),".sha")
            return address,"提交可查；待对应文件" if got else "远端待复查"
        pathstr="/".join(path)
        pathids=set(re.findall(r"(?:oeis-a|mo-|mse-|erdos-)\d+",pathstr.lower()))
        if pathids and not any(p.split(".")[0] in pathids for p in problems):
            return address,"路径题号不符"
        result=api("repos/"+owner+"/"+repo+"/contents/"+quote(pathstr,safe="/")+"?ref="+quote(ref,safe=""),'if type=="array" then "dir" else .type end')
        return address,{"dir":"成果目录已核实","file":"文件已核实"}.get(result,"远端待复查")
    if (owner,repo)==("lefttosolve2","open-math-agents") and kind in ("issues","pull") and ref.isdigit():
        comment=re.fullmatch(r"issuecomment-(\d+)",urlsplit(address).fragment)
        if comment:
            info=api(f"repos/{owner}/{repo}/issues/comments/{comment[1]}",'{author:.user.login,body,issue_url}')
            if not info: return address,"更正回执待复查"
            j=json.loads(info)
            if j.get("author","").lower()==HANDLE and j.get("issue_url","").endswith("/"+ref) and any(p.lower() in j["body"].lower() for p in problems):
                return address,"本组更正留言已核实"
            return address,"更正留言归属待核对"
        endpoint="pulls" if kind=="pull" else "issues"
        info=api(f"repos/{owner}/{repo}/{endpoint}/{ref}",'{state,merged,title,user:.user.login}')
        if not info: return address,"远端待复查"
        j=json.loads(info)
        if j["user"].lower()!=HANDLE: return address,"他人提交；待本组回执"
        if kind=="pull": return address,"上游 PR 可查 · 逐文件回执待核对"
        if not any(p.lower() in j["title"].lower() for p in problems):
            return address,"题号待对应"
        return address,"上游讨论 · "+("开放" if j["state"]=="open" else "已关闭")
    return address,"链接待核对"

def update(formal_only=False):
    cache=read(HERE/"remote-audit.json",{})
    labels=cache.get("labels",{})
    urls={}
    submissions={}
    for r in records()[0].values():
        address = url(r.get("formal_submission")) or url(r.get("site"))
        if formal_channel(address):
            submissions.setdefault(address, set()).update(r.get("expected_files", {}))
        for k in ("github","site","paper","upstream_report","formal_submission"):
            a=url(r.get(k))
            if a and not formal_only and not formal_channel(a): urls.setdefault(a,set()).add(r["problem"])
    with ThreadPoolExecutor(max_workers=4) as pool:
        futures={addr:pool.submit(check,(addr,ps)) for addr,ps in urls.items()}
        for addr,f in futures.items():
            try: labels[addr]=f.result()[1]
            except (OSError,ValueError,subprocess.SubprocessError): labels[addr]="远端待复查"
    for address, paths in submissions.items():
        match = PR.fullmatch(address)
        if match:
            manifest = read(HERE/f"PR-{match[1]}.json", {})
            paths.update(manifest.get("files", {}))
    formal = {address:snapshot(address,paths) for address,paths in submissions.items()}
    for address in submissions:
        labels.pop(address, None)
    cache.update(formal=formal, labels=labels)
    if not formal_only:
        cache["as_of"]=time.time()
    save(HERE/"remote-audit.json",cache)
    return formal
if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--formal-only", action="store_true", help="只读核对正式投稿的文件哈希和队列")
    formal_only = parser.parse_args().formal_only
    results = update(formal_only)
    if formal_only:
        for row in records()[0].values():
            address = url(row.get("formal_submission")) or url(row.get("site"))
            if address in results:
                print(row["problem"], report_label(row.get("expected_files"), results[address],
                                                   row.get("expected_sha256")), address)
