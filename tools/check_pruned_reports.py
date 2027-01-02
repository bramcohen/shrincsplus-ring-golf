"""Audit report preservation across an existing minifier run. No writes to its trees."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

STAGES = ("orig", "dtree", "mtree", "submission")
REPORT = re.compile(rb"^[ \t]*#print\s+axioms\s+(\S+)")
DECL = re.compile(rb"^[ \t]*(?:(?:protected|private|noncomputable)\s+)*"
                  rb"(?:theorem|lemma|def|abbrev|shrincs_block)\s+([^\s:(]+)", re.M)


def read(path):
    return path.read_bytes() if path.exists() else b""


def reports(data):
    return [line for line in data.splitlines() if b"#print" in line and REPORT.match(line)]


def name(line):
    return REPORT.match(line)[1].decode().removeprefix("_root_.")


def audit(root):
    manifest = root / "dead3.json"
    raw = manifest.read_bytes()
    data = json.loads(raw)
    print("dead3", sha256(raw).hexdigest(), "recorded modules", data["report"]["modules"])
    dead = data["dead"]
    sources = defaultdict(list)
    for module, values in dead.items():
        for full, *_ in values:
            sources[full.rsplit(".", 1)[-1]].append((module, full))

    counts, candidates = Counter(), Counter()
    regression = {"Uniform2752ColumnsTargets": ["meanSum", "feeSum"],
                  "VerifierPositionCode": ["check1", "check2"],
                  "VerifierRingCode": ["last2"]}
    log = (root / "fixup_log.tsv").read_bytes()
    print("fixup log", sha256(log).hexdigest())
    for row in log.decode().splitlines():
        fields = row.split("\t")
        if len(fields) >= 3 and fields[2].startswith(("#print", "#check", "#eval", "#reduce")):
            print("review fixup", row)
    digest = sha256()

    def note(kind, path, target=""):
        candidates[kind] += 1
        print(kind, path, target)

    paths = {p.relative_to(root / stage) for stage in STAGES[1:]
             for tree in ("src", "xsrc") for p in (root / stage / tree).rglob("*.lean")}
    if not paths:
        raise ValueError("empty staged tree")
    print("staged paths", len(paths))
    for module in regression:
        if Path("src", module + ".lean") not in paths:
            note("missing-witness", module)
    for path in sorted(paths):
        texts = [read(root / st / path) for st in STAGES]
        original, pruned, mini, packed = lists = list(map(reports, texts))
        for stage, lines in zip(STAGES, lists):
            counts[stage] += len(lines)
        if path.parent == Path("src") and path.stem in regression:
            for t in regression[path.stem]:
                needle = b"#print axioms " + t.encode()
                for stage, lines in zip(STAGES, lists):
                    if [line.strip() for line in lines].count(needle) != 1:
                        note("missing-witness", path, (stage, t))
                if t.encode() not in DECL.findall(texts[-1]):
                    note("missing-witness", path, ("declaration", t))
        if mini != pruned:
            note("minify-change", path)
        if packed != mini:
            note("package-change", path)
        # Repeated short names can occur in different namespaces.
        seq = iter(original)
        if not all(line in seq for line in pruned):
            note("added-or-reordered", path)
        removed = Counter(original) - Counter(pruned)
        remaining = set(DECL.findall(texts[1])) if removed else set()
        for line, multiplicity in removed.items():
            t = name(line)
            local = [x for k, x in sources[t.rsplit(".", 1)[-1]]
                     if k == path.stem and (x == t or x.endswith("." + t))]
            counts["removed"] += multiplicity
            if not local:
                note("no-local-deletion", path, t)
            if len(local) > 1:
                note("ambiguous-deletion", path, t)
            if t.encode() in remaining and line not in pruned:
                note("short-name-overlap" if local else "lost-local-report", path, t)
        for line in pruned:
            t = name(line)
            if any(k == path.stem and (x == t or x.endswith("." + t))
                   for k, x in sources[t.rsplit(".", 1)[-1]]):
                note("retained-suffix", path, t)
            digest.update(str(path).encode() + b"\t" + line + b"\n")
    if manifest.read_bytes() != raw or (root / "fixup_log.tsv").read_bytes() != log:
        raise ValueError("manifest changed during audit")
    print("counts", counts, "candidates", candidates, "retained digest", digest.hexdigest())
    return any(candidates[k] for k in ("missing-witness", "lost-local-report", "added-or-reordered",
                                        "minify-change", "package-change"))


if __name__ == "__main__":
    raise SystemExit(audit(Path(sys.argv[1])))
