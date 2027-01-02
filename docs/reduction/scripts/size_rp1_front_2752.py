"""Replay the post-D1 RP-1 and front source comparisons without editing the checkout."""
from functools import lru_cache
import os
import re
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).parent))
from size_rp1_closing_2752 import header_imports
from size_signer_joint_2752 import ALT, CONTROL, FIRST, KEEP, OWNER, PRICE, WALK, WITNESS
from size_provider_overlap_2752 import PROVIDERS

PRIOR = "67b2aa14f06284452d3ff3cbed9b126e04490182"
CERT = "c405ed2e7afccde9384fca29cbc6f64ece9d6d5d"
LATE = "d495f8e9472d8c28cd465693013f74269a6f9bc1"
FRONT = "7b3f0fd6707309adb67fef97bd57562153695df7"
BUNDLE = "1aac672a7dab871296b68ac87e17e75f8b93ef83"
FOLD = "c78f8f14fb185c70784e235bc5a136d583a4848b"


def git(*args, data=None, env=None):
    return subprocess.check_output(["git", *args], input=data, env=env)


def repair(source):
    lines = source.splitlines(keepends=True)
    prev = ""
    suffix = "uncovered started charge bucketHit StatePrice)"
    for i, line in enumerate(lines):
        if not line.strip():
            continue
        if line.startswith(" ") and prev in {"section", "end"}:
            if line.strip().startswith("{"):
                lines[i] = "variable " + line.lstrip()
            else:
                assert line.strip() == suffix
                lines[i] = ""
        prev = line.strip()
    text = "".join(lines)
    if text != source and suffix in source:
        key = "byVisits many bucket"
        assert text.count(key + "\n") == 1
        text = text.replace(key + "\n", key + " " + suffix + "\n")
    return text


def overlay(base, paths, change, env):
    git("read-tree", base, env=env)
    changed = []
    with TemporaryDirectory() as work:
        names = []
        with subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE) as proc:
            for path in sorted(paths):
                proc.stdin.write(f"{base}:{path}\n".encode())
                proc.stdin.flush()
                _, kind, length = proc.stdout.readline().split()
                assert kind == b"blob"
                old = proc.stdout.read(int(length)).decode()
                assert proc.stdout.read(1) == b"\n"
                new = change(path, old)
                if new != old:
                    target = Path(work) / str(len(changed))
                    target.write_bytes(new.encode())
                    names.append(str(target))
                    changed.append(path)
            proc.stdin.close()
        ids = git("hash-object", "-w", "--no-filters", *names).decode().splitlines()
    entries = [f"100644 {oid}\t{path}\n" for oid, path in zip(ids, changed, strict=True)]
    git("update-index", "--index-info", data="".join(entries).encode(), env=env)
    return git("write-tree", env=env).decode().strip(), len(entries)


def header_projection(base, env):
    paths = set()
    pattern = re.compile(r"^theorem ([^ :]+) :=", re.M)
    for line in git("diff", "--no-color", "-U0", PRIOR, CERT, "--", "src").decode().splitlines():
        if line.startswith("+++ b/"):
            path = line[6:]
        elif line.startswith("+") and pattern.match(line[1:]):
            paths.add(path)
    assert len(paths) == 246
    defaults = {"src/Uniform2754ChainWarmProofTrace" + s + ".lean"
                for s in ("Flat", "Quote")}
    changed = 0

    def replace(path, text):
        nonlocal changed
        if path in defaults:
            assert text.count("q + 1 := rfl)") == 1
            return text.replace("q + 1 := rfl)", "q + 1 := by rfl)")
        result, n = pattern.subn(r"abbrev \1 :=", text)
        changed += n
        return result

    tree, count = overlay(base, paths | defaults, replace, env)
    assert count == 248 and changed == 844
    print("projection", tree, count, changed)


def trees(env):
    merged = git("merge-tree", "--write-tree", CERT, LATE).decode().strip()
    files = git("diff", "--name-only", FOLD+"^", FOLD, "--", "src").decode().splitlines()
    base, count = overlay(merged, files, lambda _, s: repair(s), env)
    assert count == 13
    patch = git("diff", "--binary", BUNDLE, FRONT, "--", "src")
    git("apply", "--cached", "--whitespace=nowarn", "-", data=patch, env=env)
    front = git("write-tree", env=env).decode().strip()
    assert git("diff", "--binary", base, front, "--", "src") == patch
    print("trees", merged, base, front)
    header_projection(base, env)
    return base, front


def compare(base, front, proc):
    @lru_cache(maxsize=None)
    def read(oid):
        proc.stdin.write((oid+"\n").encode())
        proc.stdin.flush()
        obj, kind, length = proc.stdout.readline().split()
        assert obj.decode() == oid and kind == b"blob"
        data = proc.stdout.read(int(length))
        assert proc.stdout.read(1) == b"\n"
        return len(data), tuple(header_imports(data.decode()))

    def reach(blobs, roots, blocked=(), detach=False):
        todo = list(roots)
        result = {}
        while todo:
            m = todo.pop()
            if m in blobs and m not in blocked and m not in result:
                result[m], deps = read(blobs[m])
                if detach and m == WITNESS:
                    deps = tuple(d for d in deps if d != FIRST)
                todo.extend(deps)
        return result

    def measure(tree):
        blobs = {}
        for line in git("ls-tree", "-r", tree, "src").decode().splitlines():
            info, path = line.split("\t", 1)
            m = path[4:-5].replace("/", ".")
            if path.endswith(".lean") and m.split(".")[0] != "ShrincsGolf":
                blobs[m] = info.split()[-1]
        full = reach(blobs, CONTROL | ALT)
        evaluator = reach(blobs, ["Uniform2752InteriorPairFastEval2752"])
        heavy = {m: blobs[m] for m in full if "Heavy" in m}
        assert "Uniform2752HeavyInputs2752" in heavy
        print("heavy", len(heavy), sum(full[m] for m in heavy))
        cuts = {}
        for mask in ("H", "LBKC", "HLBKC"):
            blocked = {m for letter in mask for m in PROVIDERS[letter]}
            assert blocked <= full.keys()
            after = reach(blobs, CONTROL | ALT, blocked)
            cuts[mask] = after
            print(mask, "omit", len(full)-len(after), sum(full.values())-sum(after.values()),
                  "live", *(int(m in after) for m in ("Uniform2752S1bCheckFast",
                  "Uniform2752S1bEvalGen2752", "Uniform2752RetainedFrontSieveFast")))
        # RS-37 overlaps two proposed cuts. Include the additional Reader
        # roots to catch dependencies that the certificate alone misses.
        targets = ("Uniform2752SweepDonor", "Uniform2752SweepBoardPrice",
                   "Uniform2752LateProductFastDPRates")
        print("RS-37 raw", *(full[m] for m in targets))
        for mask in ("H", "L", "HL"):
            blocked = {m for letter in mask for m in PROVIDERS[letter]}
            active = cuts[mask] if mask in cuts else reach(blobs, CONTROL | ALT, blocked)
            print("RS-37 without", mask, *(int(m in active) for m in targets),
                  sum(active.get(m, 0) for m in targets))
        families = [
            {"SignLogCapNondraw2752"},
            {m for m in full if m.startswith("SignHT")},
            {"Uniform2752FinalPProduct" + suffix
             for suffix in ("ScalarV2", "EventsV2", "QuietPinV2", "C1cProto")},
        ]
        assert all(group and group <= full.keys() for group in families)
        keep = set(CONTROL) | set(ALT) | set(KEEP) | {PRICE}
        assert keep <= blobs.keys() and FIRST in read(blobs[WITNESS])[1]
        other = [
            {m for m in full if m.startswith("Uniform2752S1b") and "Load" not in m},
            *({m for m in full if m.startswith(prefix)} for prefix in (
                "Uniform2752Total", "Uniform2753", "Wire",
                "Uniform2752FinalPProductRankBridge", "Uniform2752FinalPProductStepsR")),
        ]

        def counts(groups, graph):
            for group in groups:
                live = group & graph.keys()
                yield f"{len(live)}/{sum(graph[m] for m in live)}"

        for mask in ("", "K", "C", "KC", "HLBKC"):
            blocked = {m for letter in mask for m in PROVIDERS[letter]}
            stopped = reach(blobs, keep, blocked | {OWNER, WALK}, detach=True)
            print("RS-38/59", mask or "none", "stopped", *counts(families, stopped))
            print("RS-66/67/73", mask or "none", "stopped", *counts(other, stopped))
            if mask == "HLBKC":
                print("survivors", *sorted(set.union(*other) & stopped.keys()))
        print("RS-38/59 full", *counts(families, full))
        print("RS-66/67/73 full", *counts(other, full))
        return full, evaluator, heavy, cuts

    a, x, h, c = measure(base)
    b, y, k, d = measure(front)
    assert h == k
    for mask in ("H", "HLBKC"):
        prior = mask.removeprefix("H")
        old = c[prior] if prior else a
        new = d[prior] if prior else b
        left = old.keys() - c[mask].keys()
        right = new.keys() - d[mask].keys()
        assert left <= right
        print(mask, "marginal", len(left), sum(old[m] for m in left),
              len(right), sum(new[m] for m in right))
        more = right - left
        print(mask, "additional", len(more), sum(new[m] for m in more),
              "from evaluator", len(more & (x.keys()-y.keys())))
    for name, before, after in (("full", a, b), ("evaluator", x, y),
                                ("without-H", c["H"], d["H"]),
                                ("without-five", c["HLBKC"], d["HLBKC"])):
        lost = before.keys() - after.keys()
        added = after.keys() - before.keys()
        print(name, len(before), sum(before.values()), len(after), sum(after.values()))
        print("delta", len(lost), sum(before[m] for m in lost),
              len(added), sum(after[m] for m in added),
              sum(after[m]-before[m] for m in before.keys() & after.keys()),
              sum(after.values())-sum(before.values()))


if __name__ == "__main__":
    with TemporaryDirectory() as work:
        base, front = trees(dict(os.environ, GIT_INDEX_FILE=str(Path(work)/"index")))
    with subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        compare(base, front, proc)
        proc.stdin.close()
