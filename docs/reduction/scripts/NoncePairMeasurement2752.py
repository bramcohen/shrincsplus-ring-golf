"""Compare preregistered pairs from archived queue logs without invoking Lean."""
import sys,re,subprocess,json,csv,hashlib
from pathlib import Path
from statistics import median
def parse(log, *, keep_failure=False):
    if not keep_failure and any(s in log for s in ["error:","error(","lean::","terminated abnormally"]):return None
    matches=re.findall(r"([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys",log)
    if len(matches)!=1:return None
    t,u,s=[round(float(x)*100) for x in matches[0]]
    rest=[]
    for fld in ("maximum resident set size","page reclaims","page faults"):
        a=re.findall(r"(?m)^\s*(\d+)\s+"+fld,log)
        rest.append(int(a[0]) if len(a)==1 else None)
    if rest[0] is None:return None
    return (u,s,u+s,t,*rest)

if __name__ == "__main__":
    control,treatment,baseline,changed=sys.argv[1:]
    control,treatment=map(Path,(control,treatment))
    entries="Alias29PortProb Expand Uniform2752CoupledExchange Uniform2752PlayerPathCount Uniform2752SpillTail".split()
    clients="Uniform2752MarkedTail Uniform2752ReaderExchange".split()
    def git(*args):
        return subprocess.check_output(["git",*args])
    if len(git("diff","--name-only",baseline,changed,"--","src").splitlines())==7:
        entries+="ReaderPMCopies2752 ReaderPMTuple2752".split()
    assert set(git("diff","--name-only",baseline,changed,"--","src").decode().splitlines())=={"src/"+m+".lean" for m in entries}
    def read(job,m,expected):
        manifest=job/"MANIFEST.tsv"
        if manifest.exists():
            with manifest.open() as f:
                row=next((r for r in csv.DictReader(f,delimiter="\t") if r["module"]==m),None)
            if row is None or row["state"]!="build" or row["sha256"]!=hashlib.sha256(expected).hexdigest():
                print(m,job.name,"missing or cached or different",row)
                return None
        src=job/(m+".lean")
        if not src.is_file() or src.read_bytes()!=expected:
            print(m,job.name,"unmatched source")
            return None
        log=src.with_suffix(".log")
        if not log.is_file() or not src.with_suffix(".olean").is_file():
            print(m,job.name,"missing log or object")
            return None
        data=log.read_text(errors="replace")
        for line in data.splitlines():
            if "depends on axioms" in line or "does not depend on any axioms" in line:print(m,job.name,line)
        return parse(data)
    def meta(folder,ref):
        p=folder.parent.parent/"done"/(folder.name+".json")
        if p.exists():
            j=json.loads(p.read_bytes())
            print(folder.name,j.get("result"),j.get("submitted"),j.get("sha"))
            assert git("rev-parse",ref)==git("rev-parse",j["sha"])
            assert set(j["probe"])==set(entries+clients)
        else:print(folder.name,"no done metadata, provisional")
    meta(control,baseline)
    meta(treatment,changed)
    print("units userCs sysCs cpuCs realCs RSSbytes reclaims faults")
    deltas=[]
    for m in entries+clients:
        b,a=[git("show",r+":src/"+m+".lean") for r in [baseline,changed]]
        if m in entries:
            assert b.startswith(b"import Mathlib\n") and b.replace(b"import Mathlib\n",b"import Mathlib.Tactic\nimport Mathlib.Data.Nat.Bitwise\n",1)==a
        else:assert b==a
        old,new=read(control,m,b),read(treatment,m,a)
        print(m,old,new)
        if old is None or new is None:
            print("EXCLUDED",m)
            continue
        delta=tuple(y-x if x is not None and y is not None else None for x,y in zip(old,new))
        print("delta",m,*delta)
        deltas.append(delta)
    if deltas:
        print("matched",len(deltas),"of",len(entries+clients),"sum userCs sysCs cpuCs",*[sum(d[i] for d in deltas) for i in range(3)],"median RSS delta",median(d[4] for d in deltas))
    if len(deltas)!=len(entries+clients):sys.exit(2)
