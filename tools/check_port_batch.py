"""Compare batch 1 TSVs to Git objects. No Lean, Lake or checkout required."""
import argparse
import csv
import hashlib
import re
import subprocess
import tomllib
from collections import defaultdict
from pathlib import Path

BASE = "1c37db3f2295bb15074ce1b23556db22157264b1"
GROUPS = "profile width high product small".split()
PINS = dict(zip(GROUPS, [
    "e95bd9a25f29bca678f46828a246214f7a4ba65d0137416a5d3fa75c0f0a3ce9",
    "35728107d99e09612781ecc34e868bcd18df9cb4b569eff264d1da1a9ba85969",
    "f906c9204c2ae5f3884584d080ee3a6330835e26286a36c57cb5e3f8356160fd",
    "c910f607d05a85d19019c0874b4d640259321903540aab1f257169f51cf5a877",
    "2a721479886a4b4ffa939c187650a1aef79089bd6b1998d78055894d623642cd",
], strict=True))
PINS["q6"] = "168d4ec4e64438233a76794b032b92b70816cbaa36b9b1be6c3535b306bbdd8d"
PINS.update(
    alias="602252f8742fcb70d8eb7c0f9b2d059da57e3d07c17646b9527e45aae8e07091",
    chain="32883c128014e53983e8388a56d89c17ec6e06dc9979913111dea225d08b2de2",
    fusion="ba85ba592a2181f16114e92d80ef835a3609578fc21f6ee8160a165891258aea",
    outside="18852ebda110d45449511d8991714ec87a28e69eb306966aaadc8a6e94994d6e",
    review="f05e7c92e8e6e9dcd046d85e5358850f94e17cc1917d0f39033af06b9b1217c9",
    rim="aa65312f7a7bac84167c15ff047a4c0ac79166c8aa0ed0764e6026ce911197e9",
)
EXTERNAL = set("VCVio RiscvZkvm Mathlib Lean Init Std Batteries Aesop Qq Plausible ProofWidgets ImportGraph LeanSearchClient".split())
IMPORT = re.compile(rb"^(import[ \t]+)([^ \t\r\n]+)", re.M)
HEADER = re.compile(rb"^(?:[ \t]*(?:@\[[^\n]*?\]|private|protected|unsafe|partial|noncomputable|local|scoped|nonrec)[ \t]+)*[ \t]*(?:theorem|lemma|def|abbrev)\s+\S+", re.M)


def git(*args):
    return subprocess.check_output(["git", *args]).decode().splitlines()


def blob(data):
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def read(proc, spec):
    proc.stdin.write(spec.encode() + b"\n")
    proc.stdin.flush()
    fields = proc.stdout.readline().split()
    if fields[-1] == b"missing":
        raise FileNotFoundError(spec)
    oid, kind, size = fields
    data = proc.stdout.read(int(size))
    if proc.stdout.read(1) != b"\n" or kind != b"blob" or blob(data) != oid.decode():
        raise ValueError(spec)
    return data


def inventory(rev):
    return {path[4:-5].replace("/", "."): meta.split()[2]
            for line in git("ls-tree", "-r", rev, "src")
            for meta, path in [line.split("\t", 1)] if path.endswith(".lean")}


def signatures(data):
    # Diagnostic lexical diff. The acceptance test also compares the full bytes.
    for match in HEADER.finditer(data):
        depth = 0
        for token in DELIMS.finditer(data, match.end()):
            value = token.group()
            if value in (b"(", b"[", b"{"):
                depth += 1
            elif value in (b")", b"]", b"}"):
                depth -= 1
            elif not depth:
                yield data[match.start():token.start()].strip()
                break


DELIMS = re.compile(rb":=|\bwhere\b|[(){}\[\]]|\n[ \t]*\|")


def transform(data, rows, report):
    edits = {}
    for r in rows:
        action = r["action"]
        if action in {"REDIRECT", "RENAME", "WIDTH", "SCALE"}:
            key = r["old"].encode()
            if key in edits:
                report("duplicate edit " + r["old"])
            edits[key] = r["new"].encode()
        elif action == "DROP":
            line = b"import " + r["old"].encode() + b"\n"
            data, n = re.subn(b"^" + re.escape(line), b"", data, flags=re.M)
            if n != 1:
                report("failed DROP " + r["old"])
        elif action == "GENERATE+EXPORT":
            data, n = re.subn(rb"^((?:namespace|end) \S+\.PairedLow)\.WidthReplay$", rb"\1", data, flags=re.M)
            if n != 2:
                report("export count %d" % n)
        elif action not in {"GENERATE", "RECONCILE", "RECOVER", "ADD"}:
            report("unknown action " + action)
    before = {name for _, name in IMPORT.findall(data)}
    data = IMPORT.sub(lambda m: m[1] + edits.get(m[2], m[2]), data)
    after = {m[1] for m in IMPORT.findall(data)}
    for old, new in edits.items():
        if old not in before or old in after or new not in after:
            report("unapplied " + old.decode() + " -> " + new.decode())
    return data


def lake(data):
    config = tomllib.loads(data.decode())
    lib = next(x for x in config["lean_lib"] if x["name"] == "Uniform2754")
    return config, lib.pop("globs")


def audit(args, proc):
    tasks = defaultdict(list)
    owners = {}
    groups = set(args.group.split("+"))
    small_support = groups == {"small", "fieldtags"}
    if small_support:
        groups = {"small", "outside"}
    if not groups <= PINS.keys():
        raise ValueError("unknown group")
    for group in GROUPS + sorted(groups - set(GROUPS)):
        directory = args.directory if group in GROUPS else args.directory.parent / "batch2"
        manifest = directory / (group + ".tsv")
        if hashlib.sha256(manifest.read_bytes()).hexdigest() != PINS[group]:
            raise ValueError("unexpected manifest " + group)
        with manifest.open() as f:
            for i, row in enumerate(csv.DictReader(f, delimiter="\t"), 2):
                if small_support and group == "outside" and row["target"] != "ShrinkFieldTags2752":
                    continue
                if group == "review" and row["action"] != "RECOVER":
                    continue
                name = row["target"]
                if owners.setdefault(name, group) != group:
                    raise ValueError("overlapping groups " + name)
                if group in groups:
                    tasks[name].append((i, row))
    issues = []
    review = args.directory.parent / "batch2" / "review.tsv"
    if hashlib.sha256(review.read_bytes()).hexdigest() != PINS["review"]:
        raise ValueError("unexpected review manifest")
    with review.open() as f:
        drift = list(csv.DictReader(f, delimiter="\t"))
    base = inventory(BASE)
    tip = git("rev-parse", "--verify", args.rev + "^{commit}")[0] if args.rev else None
    actual = inventory(tip) if tip else dict.fromkeys(tasks) | base
    if tip:
        if args.coordinated:
            scan = subprocess.run(["git", "grep", "-lF", "ClosedProfile", tip, "--", "*.lean"],
                                  stdout=subprocess.PIPE, text=True)
            if scan.returncode != 1:
                scan.check_returncode()
            issues.extend("stale ClosedProfile " + p for p in scan.stdout.splitlines())
        fork = git("merge-base", tip, args.main)[0]
        allowed = {"src/" + name + ".lean" for name in tasks} | {"lakefile.toml"}
        paths = set(git("log", "--first-parent", "--diff-merges=first-parent",
                        "--no-renames", "--format=", "--name-only", fork + ".." + tip))
        paths.update(git("diff", "--no-renames", "--name-only", fork, tip))
        issues.extend("outside scope " + path for path in sorted(paths - allowed - {""}))
        config, old = lake(read(proc, fork + ":lakefile.toml"))
        changed, new = lake(read(proc, tip + ":lakefile.toml"))
        if config != changed or len(set(new)) != len(new):
            issues.append("unrelated Lake settings or duplicate globs")
        issues.extend("removed glob " + m for m in sorted(set(old) - set(new)))
        issues.extend("unlisted glob " + m for m in sorted(set(new) - set(old) - tasks.keys()))
        added = (actual.keys() - inventory(fork).keys()) | ((tasks.keys() & actual.keys()) - base.keys())
        issues.extend("missing glob " + m for m in sorted(added - set(new)))
    for i, row in enumerate(drift, 2):
        name = row["target"]
        prefix = f"review:{i} {name} "
        path = row["source"] + ".lean"
        try:
            source = ((args.recovered / path).read_bytes() if row["action"] == "RECOVER"
                      else read(proc, row["ref"] + ":src/" + path))
        except FileNotFoundError:
            issues.append(prefix + "missing input")
            continue
        if blob(source) != row["blob"] or base.get(name, "-") != row["mainBlob"]:
            issues.append(prefix + "input drift")
        if row["action"] == "RECONCILE" or name == "SignLogCode2752":
            if actual.get(name) != base.get(name):
                issues.append(prefix + "signer drift from main")
            if args.verbose and name in base:
                old = list(signatures(source))
                current = list(signatures(read(proc, base[name])))
                print(prefix + ("signature drift" if current != old else "same lexical signatures"))
        elif tip and name in actual and actual[name] != row["blob"]:
            issues.append(prefix + "recovered input changed")
    supplied = set()
    for ref in args.supplier:
        modules = inventory(ref)
        _, globs = lake(read(proc, ref + ":lakefile.toml"))
        supplied.update(modules.keys() & set(globs))
    count = raw = edited = declarations = retained = coordinated = 0
    for name, group in tasks.items():
        rows = [r for _, r in group]
        r = rows[0]
        prefix = (owners[name] + ":" if len(groups) > 1 else "") + ",".join(str(i) for i, _ in group) + " " + name + " "
        def report(msg):
            issues.append(prefix + msg)
        if any(len({x[key] for x in rows}) != 1 for key in ("ref", "source", "blob", "mainBlob", "Sbytes")):
            report("inconsistent rows")
        if base.get(name, "-") != r["mainBlob"]:
            report("mainBlob mismatch")
        path = r["source"] + ".lean"
        try:
            if any(x["action"].startswith("GENERATE") for x in rows):
                data = (args.generated / path).read_bytes()
            elif r["ref"] == "recovered-src":
                data = (args.recovered / path).read_bytes()
            else:
                data = read(proc, r["ref"] + ":src/" + path)
        except FileNotFoundError as exc:
            report("missing source " + str(exc))
            continue
        if blob(data) != r["blob"]:
            report("source hash " + blob(data) + " expected " + r["blob"])
        expected = transform(data, rows, report)
        if len(expected) != int(r["Sbytes"]) - 10 * sum(x["action"] == "RENAME" for x in rows):
            report("Sbytes discrepancy " + str(len(expected) - int(r["Sbytes"])))
        if args.coordinated and owners[name] in ("profile", "width") and b"ClosedProfile" in expected:
            expected = expected.replace(b"ClosedProfile", b"Profile")
            coordinated += 1
        if args.coordinated and owners[name] == "rim" and (15 <= group[0][0] <= 27 or 44 <= group[0][0] <= 46):
            expected, n = re.subn(
                rb"^((?:namespace|end) \S+\.RimArithmetic(?:\.Reduced)?)\.Closed(?:AB|Banks|Tables)$",
                rb"\1", expected, flags=re.M)
            if n != 2:
                report("expected a pair of Rim namespace edits")
            coordinated += 1
        if args.coordinated and name == "Uniform2754ChainRimAccepted":
            old = b"priceEq Fusion.completed34.2 c i hi"
            if expected.count(old) != 1:
                report("expected a unique Fusion proof reference")
            expected = expected.replace(old, b"priceEq Fusion.completed34_by_rows.2 c i hi")
        if name not in actual:
            report("absent")
            continue
        result = read(proc, tip + ":src/" + name + ".lean") if tip else expected
        keep = (args.retain_cells and owners[name] == "product"
                and name in {"Uniform2752FinalPProductScalarCellsC", "Uniform2752FinalPProductScalarCellsE"}
                and blob(result) == r["mainBlob"])
        if keep:
            retained += 1
            print(prefix + "interim main blob retained for scalar split")
        elif result != expected:
            reason = ""
            if result == expected.replace(b"ClosedProfile", b"Profile"):
                reason = " (ClosedProfile -> Profile only)"
            elif blob(result) == r["mainBlob"]:
                reason = " (retained main)"
            report("output hash " + blob(result) + " expected " + blob(expected) + reason)
        elif data == result:
            raw += 1
        else:
            edited += 1
        if not keep and (result != data or r["mainBlob"] != "-"):
            src = list(signatures(data))
            dst = list(signatures(result))
            declarations += len(src)
            if src != dst:
                report("signature diff %d -> %d" % (len(src), len(dst)))
        for line in re.findall(rb"^(?:(?:public|meta|private)[ \t]+)*import[ \t]+([^\n]*)", result, re.M):
            for word in line.split(b"--")[0].split():
                if word.startswith(b"/-"):
                    break
                mod = word.decode()
                if mod != "all" and mod not in actual and mod not in supplied and mod.split(".")[0] not in EXTERNAL:
                    report("missing name " + mod + " supplier " + owners.get(mod, "?"))
        count += len(rows)
    print(args.group, tip or "reference", count, "rows", raw, "raw", edited, "edited",
          declarations, "source signatures", retained, "retained", coordinated, "renamed",
          len(issues), "issues")
    for issue in issues:
        print(issue)
    return bool(issues)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("group", help="one or more names joined with + from " + ", ".join(PINS) + " or small+fieldtags")
    parser.add_argument("rev", nargs="?", help="omit for reference-only preflight")
    parser.add_argument("--coordinated", action="store_true",
                        help="require coordinated Profile, Rim namespace and Fusion edits per SPorts")
    parser.add_argument("--retain-cells", action="store_true",
                        help="allow the two main Cells blobs pending the scalar split")
    parser.add_argument("--supplier", action="append", default=[],
                        help="also count module names present in this Git tree and its globs")
    parser.add_argument("--verbose", action="store_true")
    parser.add_argument("--main", default=BASE)
    parser.add_argument("--generated", type=Path, default=Path("generated"))
    parser.add_argument("--recovered", type=Path, default=Path("recovered-src"))
    with subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as objects:
        raise SystemExit(audit(parser.parse_args(), objects))
