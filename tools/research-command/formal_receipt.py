"""Read-only, per-file confirmation for the math command board."""
import json
import re
import subprocess
from datetime import datetime, timezone
from urllib.parse import urlencode
from urllib.request import Request, urlopen
from settings import HANDLE

REPO = "lefttosolve2/open-math-agents"
PR = re.compile(r"https://github\.com/lefttosolve2/open-math-agents/pull/([1-9]\d*)(?:/files)?/?(?:#(?!issuecomment-).*)?")
RECEIPT = re.compile(r"https://lefttosolve\.com/r/([1-9]\d*)/?")
FILE = r"(?:proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean"
TABLE_PATH = re.compile(r"\| `(" + FILE + r")` \|")
PENDING = "文件哈希或队列待核对"


def expected_files(record):
    """Hashes recorded at verification time, including older receipt formats."""
    rows = record.get("formal_files")
    if rows is None:
        rows = [{
            "upstream_path": record.get("formal_submission_path") or record.get("upstream_path"),
            "git_blob": record.get("formal_submission_blob") or record.get("verified_git_blob")
                        or record.get("formal_pr_blob") or record.get("blob"),
        }]
    result = {}
    if not isinstance(rows, list):
        return {}
    for row in rows:
        if not isinstance(row, dict):
            return {}
        path, blob = row.get("upstream_path"), row.get("git_blob")
        if not isinstance(path, str) or not isinstance(blob, str):
            return {}
        if not re.fullmatch(FILE, path) or not re.fullmatch(r"[a-f0-9]{40}", blob):
            return {}
        if path in result and result[path] != blob:
            return {}
        result[path] = blob
    return result


def graphql(query, **variables):
    payload = json.dumps({"query": query, "variables": variables}).encode()
    for attempt in range(2):
        try:
            proc = subprocess.run(["gh", "api", "graphql", "--input", "-"], input=payload,
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=30)
            response = json.loads(proc.stdout)
            if proc.returncode or response.get("errors") or not response.get("data"):
                raise ValueError("GitHub 查询不完整")
            return response["data"]
        except (ValueError, subprocess.TimeoutExpired):
            if attempt:
                raise


def site_json(path):
    with urlopen(Request("https://lefttosolve.com/" + path,
                         headers={"User-Agent": "math-command-receipt-audit"}), timeout=18) as resp:
        return json.load(resp)

def github(path):
    proc = subprocess.run(["gh", "api", path], capture_output=True, timeout=25)
    if proc.returncode:
        raise ValueError("GitHub 接口暂不可读")
    return json.loads(proc.stdout)


def verify_pr(number, paths):
    pr = github(f"repos/{REPO}/pulls/{number}")
    if pr["base"]["ref"] != "main" or pr["user"]["login"].lower() != HANDLE:
        return {"label": "上游 PR 归属或目标分支不符"}
    head = pr["head"]["sha"]
    if pr["state"] == "closed" and not pr["merged"]:
        return {"label": "上游 PR 已关闭，逐文件结果待核对", "head": head}
    query = """query($n:Int!,$cursor:String){repository(owner:"lefttosolve2",name:"open-math-agents"){
        pullRequest(number:$n){headRefOid files(first:100,after:$cursor){nodes{path changeType} pageInfo{hasNextPage endCursor}}}}}"""
    changes = {}
    cursor = None
    while True:
        page_pr = graphql(query, n=number, cursor=cursor)["repository"]["pullRequest"]
        if head != page_pr["headRefOid"]:
            raise ValueError("读取期间 head 已变更")
        for row in page_pr["files"]["nodes"]:
            changes[row["path"]] = row["changeType"]
        page = page_pr["files"]["pageInfo"]
        if not page["hasNextPage"]:
            break
        if not page["endCursor"] or page["endCursor"] == cursor:
            raise ValueError("GitHub 文件分页不完整")
        cursor = page["endCursor"]
    if len(changes) != pr["changed_files"]:
        raise ValueError("GitHub 文件列表不完整")

    changed = sorted(p for p in paths if changes.get(p) in {"ADDED", "MODIFIED", "RENAMED"})
    if not changed:
        return {"label": "PR 缺少对应文件改动", "head": head}
    merged = pr["merged"]
    revision = pr["merge_commit_sha"] if merged else head
    # Read immutable objects and recheck the live head in the same query.
    objects = " ".join(f'f{i}:object(expression:{json.dumps(revision + ":" + p)}){{... on Blob{{oid}}}}'
                       for i, p in enumerate(changed))
    repository = 'repository(owner:"lefttosolve2",name:"open-math-agents")'
    data = graphql("query($n:Int!){" + repository + "{pullRequest(number:$n){headRefOid state} " +
                   objects + "}}", n=number)["repository"]
    if data["pullRequest"] != {"headRefOid": head, "state": "MERGED" if merged else "OPEN"}:
        raise ValueError("读取期间 PR 已变化")
    blobs = {p: (data.get(f"f{i}") or {}).get("oid") for i, p in enumerate(changed)}
    if merged:
        return {"label": "合并提交已含核验版本", "head": head, "revision": revision, "files": blobs}
    if pr["title"].lstrip().lower().startswith("[batch]"):
        # Same filters as batch_lib.sh, scoped to the owner and opening second.
        search = (f'repo:{REPO} is:pr is:open base:main in:title "[batch]" '
                  f'author:{HANDLE} created:{pr["created_at"]}..{pr["created_at"]}')
        result = github("search/issues?" + urlencode({"q": search, "per_page": 100}))
        entry = next((r for r in result["items"] if r["number"] == number and r["state"] == "open"
                      and r["title"].lstrip().lower().startswith("[batch]")), None)
        if not entry:
            return {"label": "批次候选队列待核对", "head": head}
        listed = set(TABLE_PATH.findall(entry["body"] or ""))
        return {"label": "已确认收件 · 批次候选队列", "head": head,
                "files": {p: oid for p, oid in blobs.items() if p in listed}}
    pending = site_json("api/pending?handle=" + HANDLE)
    item = next((r for r in pending.get("submissions", []) if r.get("pr") == number
                 and r.get("state") in {"queued", "checking", "verdict", "review", "checked"}), None)
    if (not pending.get("asOf") or not item or
            datetime.fromisoformat(pending["asOf"].replace("Z", "+00:00")) <
            datetime.fromisoformat(pr["updated_at"].replace("Z", "+00:00"))):
        return {"label": "单件队列待核对", "head": head}
    return {"label": "已确认收件 · 单件队列", "head": head, "files": blobs}


def verify_site(seq):
    receipt = site_json("r/" + str(seq))
    if receipt.get("seq") != seq or receipt.get("handle", "").lower() != HANDLE:
        return {"label": "网站回执归属待核对"}
    # The public receipt links to the signed submission for its per-file hashes.
    if not receipt.get("gitBlob") or not receipt.get("sha256"):
        route = receipt.get("submission", "")
        if not re.fullmatch(r"/api/submissions/[a-f0-9]+", route):
            return {"label": PENDING}
        submission = site_json(route.lstrip("/"))
        matches = [row for row in submission["receipts"] if row.get("seq") == seq
                   and all(row.get(k) == receipt.get(k) for k in ("handle", "path", "receivedAt", "entryHash"))]
        if len(matches) != 1 or submission.get("handle", "").lower() != HANDLE:
            return {"label": PENDING}
        receipt = matches[0]
    state = receipt.get("state")
    if state not in {"queued", "claimed", "landed"} or not receipt.get("receivedAt"):
        return {"label": "网站回执状态待复核", "state": state}
    return {"label": "网站已落库 · 待核记分" if state == "landed" else "已确认收件 · 网站队列",
            "seq": seq, "state": state, "received_at": receipt.get("receivedAt"),
            "files": {receipt["path"]: receipt["gitBlob"]},
            "sha256": {receipt["path"]: receipt["sha256"]}}


def snapshot(address, paths):
    checked = datetime.now(timezone.utc).isoformat(timespec="seconds")
    try:
        match = PR.fullmatch(address)
        if match:
            evidence = verify_pr(int(match[1]), paths)
        else:
            evidence = verify_site(int(RECEIPT.fullmatch(address)[1]))
    except (OSError, ValueError, TypeError, KeyError, AttributeError, subprocess.SubprocessError):
        evidence = {"label": PENDING}
    return {**evidence, "checked_at": checked}


def report_label(expected, evidence, digests=None):
    if not expected or not evidence:
        return PENDING
    files = evidence.get("files")
    if files is None:
        label = evidence.get("label", PENDING)
        return PENDING if label.startswith(("已确认", "合并提交", "网站已落库")) else label
    if not all(files.get(path) == blob for path, blob in expected.items()):
        return PENDING
    if "seq" in evidence and not all(
        re.fullmatch(r"[a-f0-9]{64}", (digests or {}).get(path, ""))
        and evidence.get("sha256", {}).get(path) == digests[path] for path in expected
    ):
        return PENDING
    return evidence["label"]


def formal_channel(address):
    return bool(PR.fullmatch(address) or RECEIPT.fullmatch(address))
