"""Check the six packet modules and six index callers from archived logs."""
from collections import Counter
from pathlib import Path
import csv, hashlib, json, re, runpy, subprocess, sys

pair = runpy.run_path(str(Path(__file__).with_name("NonceKernelPairs2752.py")))
base = "e5218de4e6e82e71d16cc62501eff15100042dc3"
candidate = "4c7caa031aa416d1135385e2d47e5e09fc25f105"
positive = "660cf97be7da07e098a90fab57deed94bcec6a6a"
prefix = "Alias29ContactsPairGather"
quads = [prefix+"Quad"+str(i)+"0" for i in range(6)]
row3 = [prefix+"Quad3"+str(i) for i in range(1,7)]
indices = [prefix+"Index"+str(i) for i in range(6)]

def source(rev, m):
    return subprocess.check_output(["git", "show", rev+":src/"+m+".lean"])

def audit(folder, rev, m):
    times, _, lines = pair["read"](folder, m, source(rev, m))
    expected = re.findall(r"(?m)^#print axioms +(\S+)", source(rev, m).decode())
    if Counter(name for name, _ in lines) != Counter("Alias29.PairLite."+q for q in expected):
        raise ValueError("wrong axiom names")
    print(m, "CPU real RSS", times[2]/100, times[3]/100, times[4])
    for name, used in lines:
        print(m, name, used or "none")
    return times

def main(root):
    for m in quads+indices+row3:
        src = source(positive, m)
        if m not in row3 and src!=source(candidate, m):
            raise ValueError(m)
        restored = src.replace(b"import GatherCache2752", b"import ShrinkGather2752")
        restored = restored.replace(b"eval% gatherCached ", b"eval% gatherData ")
        if restored != source(base, m) or src.count(b"#print axioms ") != (7-int(m[-1]) if m not in indices else 1):
            raise ValueError(m)
    old = root/"P-20261231T065249-primary-portalias1"
    controls = {m:audit(old, base, m) for m in (quads[0],row3[-1])}
    traces = {}
    for folder, rev in [(old, base), (root/"P-20261231T072222-primary-portint2",
                                      "f480d41e26707500e8d8d0ca9d27c11e183e5109")]:
        with (folder/"MANIFEST.tsv").open() as f:
            rows = {r["module"]:r for r in csv.DictReader(f, delimiter="\t")}
        for m in quads+row3+[prefix, prefix+"Cell", "ShrinkGather2752"]:
            raw = source(rev, m)
            sig = (rows[m]["sha256"], rows[m]["trace"])
            if sig[0]!=hashlib.sha256(raw).hexdigest() or traces.setdefault(m,sig)!=sig:
                raise ValueError(("source or trace mismatch", m))
            if m not in quads[1:4] and not (m in row3[:-1] and folder==old):
                continue
            if rows[m]["state"]!="build" or (folder/(m+".lean")).read_bytes()!=raw:
                raise ValueError(m)
            if not re.search(r"(?m)^"+m+r" rc 124 ", (folder/"build.out").read_text()):
                raise ValueError("missing timeout")
            log = (folder/(m+".log")).read_text()
            if (folder/(m+".olean")).exists() or "axioms" in log:
                raise ValueError(("inspect partial output", m))
            t = pair["parse"](log, keep_failure=True)
            print(folder.name, m, "censored CPU real RSS", t[2]/100, t[3]/100, t[4])
    accepted = set()
    for label, rev, targets in [
        ("primary-gathercache1", candidate, quads[1:2]),
        ("primary-gatherpos1", positive, [quads[1],row3[0]]),
        ("primary-gathercache2", candidate, quads[:1]+quads[2:]+indices),
        ("astra-w22-gatherpositive3", positive, row3+[indices[3]]),
    ]:
        done = sorted((root.parent/"done").glob("*-"+label+".json"))
        if not done:
            print(label, "no result")
        for meta in done:
            job = meta.stem
            d = json.loads(meta.read_bytes())
            if d.get("result")!="PASS":
                print(job, "excluded", d.get("result","no result"))
                continue
            if d["sha"]!=rev or sorted(d["probe"])!=sorted(targets):
                raise ValueError(job)
            folder = root/job
            with (folder/"MANIFEST.tsv").open() as f:
                records = {r["module"]:r for r in csv.DictReader(f, delimiter="\t")}
            for m in targets:
                row = records[m]
                if row["sha256"]!=hashlib.sha256(source(rev,m)).hexdigest():
                    raise ValueError(m)
                key = (m,row["sha256"],row["trace"])
                if row["state"]=="cached":
                    print(job,m,"cached", "prior matched" if key in accepted else "unverified")
                    continue
                t = audit(folder, rev, m)
                accepted.add(key)
                if m in controls:
                    print(m, "CPU saved", (controls[m][2]-t[2])/100)
    print("validated source and trace combinations", len(accepted))
    # Verify individual completed processes even if unrelated roots are still open.
    folder = root/"P-20261231T121056-primary-int3e"
    rev = "c36213ee2f8f7970f7d70bade277c6b8540d0e5b"
    with (folder/"MANIFEST.tsv").open() as f:
        records = {r["module"]:r for r in csv.DictReader(f, delimiter="\t")}
    savings = 0
    for m in quads[:5]+row3:
        row = records[m]
        raw = source(rev,m)
        if raw!=source(positive,m) or row["sha256"]!=hashlib.sha256(raw).hexdigest():
            raise ValueError(m)
        if not (folder/(m+".olean")).is_file():
            raise ValueError(("no compiled object",m))
        if row["state"]=="cached":
            if (m,row["sha256"],row["trace"]) not in accepted:
                raise ValueError(("unverified cache",m))
            print("Int3e",m,"verified cache")
            continue
        t = audit(folder,rev,m)
        accepted.add((m,row["sha256"],row["trace"]))
        if m in controls:
            delta = controls[m][2]-t[2]
            print("Int3e",m,"CPU saved",delta/100)
            savings += delta
    print("Int3e joint Quad00 and Quad36 CPU saved",savings/100)

    # Compare all edited Quads against a single original and final source.
    final = "07cc29e1e5e1d7d8eef4ea0a636fadfc868e3cfd"
    targets = quads + [prefix+"Quad"+str(i)+str(j) for i in range(3,6) for j in range(1,7)]
    with (old/"MANIFEST.tsv").open() as f:
        before = {r["module"]:r for r in csv.DictReader(f, delimiter="\t")}
    old_build = (old/"build.out").read_text()
    combined = {}
    for arm in "ij":
        folder = root/("P-20261231T123730-primary-int3"+arm)
        if not (folder/"MANIFEST.tsv").is_file():
            continue
        with (folder/"MANIFEST.tsv").open() as f:
            records = {r["module"]:r for r in csv.DictReader(f, delimiter="\t")}
        for m in targets:
            raw = source(final,m)
            original = source(base,m)
            if raw.replace(b"import GatherCache2752", b"import ShrinkGather2752").replace(
                    b"eval% gatherCached ", b"eval% gatherData ") != original:
                raise ValueError(("unexpected edit", m))
            row = records[m]
            if row["sha256"]!=hashlib.sha256(raw).hexdigest():
                raise ValueError(m)
            trace = row["trace"]
            if m in combined and combined[m][0] != trace:
                raise ValueError(("trace mismatch",m))
            if row["state"]=="cached":
                print(arm,m,"prior trace checked" if (m,row["sha256"],trace) in accepted else "cached")
                continue
            if not (folder/(m+".olean")).is_file() or not (folder/(m+".log")).is_file():
                print(arm,m,"no fresh completed object and log")
                continue
            t = audit(folder,final,m)
            accepted.add((m,row["sha256"],trace))
            if m in combined:
                print(arm,m,"repeat excluded from totals")
                continue
            timed = bool(re.search(r"(?m)^"+m+r" rc 124 ",old_build))
            if timed:
                if before[m]["sha256"] != hashlib.sha256(original).hexdigest() or (
                        old/(m+".lean")).read_bytes()!=original:
                    raise ValueError(("control source mismatch",m))
                log = (old/(m+".log")).read_text()
                if (old/(m+".olean")).exists() or "axioms" in log:
                    raise ValueError(("inspect control",m))
                print(m,"old timeout CPU_cs real_cs RSS_B",pair["parse"](log,keep_failure=True)[2:5])
            combined[m] = (trace,t[2],timed)
    print("fresh IJ unique",len(combined),"CPU",sum(v[1] for v in combined.values())/100,
          "old timeouts",sum(v[2] for v in combined.values()))


def close_gather(root):
    """Replay archived individual objects, independent of downstream job status."""
    final = "07cc29e1e5e1d7d8eef4ea0a636fadfc868e3cfd"
    jobs = {
        "i": "P-20261231T123730-primary-int3i",
        "e": "P-20261231T121056-primary-int3e",
        "cache": "P-20261231T100020-primary-gathercache1",
        "pos": "P-20261231T120229-primary-gatherpos1",
        "old": "P-20261231T065249-primary-portalias1",
    }
    rows = {}
    for k, j in jobs.items():
        with (root/j/"MANIFEST.tsv").open() as f:
            rows[k] = {r["module"]:r for r in csv.DictReader(f, delimiter="\t")}
    total = Counter()
    reports = set()
    for m in [prefix+f"Quad{i}{j}" for i in range(6) for j in range(7)] + indices:
        raw = source(final, m)
        h = hashlib.sha256(raw).hexdigest()
        current = rows["i"][m]
        if h != current["sha256"] or not (root/jobs["i"]/(m+".olean")).is_file():
            raise ValueError(("missing final object or source mismatch",m))
        for k,job in jobs.items():
            row = rows[k].get(m)
            if not row or row["state"]!="build" or row["sha256"]!=h or row["trace"]!=current["trace"]:
                continue
            times,_,lines = pair["read"](root/job, m, raw)
            break
        else:
            raise ValueError(("missing source and trace matched process",m))
        group = "index" if m in indices else "original" if k=="old" else "edited"
        if (raw==source(base,m)) != (group!="edited"):
            raise ValueError(("edit classification",m))
        expected = {"Alias29.PairLite."+q for q in re.findall(r"(?m)^#print axioms +(\S+)",raw.decode())}
        allowed = "propext, Quot.sound" if group=="index" else "propext"
        if (len(lines)!=len(expected) or expected & reports or
                set(lines)!={(n,allowed) for n in expected}):
            raise ValueError(("unexpected report",m,lines))
        reports.update(expected)
        total[group]+=1
        total[group+"Reports"]+=len(lines)
        total[group+"CPUcs"]+=times[2]
        total[group+"PeakB"]=max(total[group+"PeakB"],times[4])
        print("receipt",group,k,m,times[2],times[3],times[4],len(lines),allowed)
    if (total["edited"],total["editedReports"],total["original"],total["originalReports"],
            total["index"],total["indexReports"])!=(24,105,18,63,6,6):
        raise ValueError(total)
    print("Gather receipts",sorted(total.items()))


if __name__=="__main__":
    (close_gather if sys.argv[2:]==["--receipts"] else main)(Path(sys.argv[1]))
