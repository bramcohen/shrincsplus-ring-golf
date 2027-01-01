#!/usr/bin/env python3
"""Report declaration and axiom evidence from a single trusted Lean build."""
import argparse
import csv
from collections import defaultdict
from functools import cache
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile
import tomllib

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULE = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*")
FAST = re.compile(
    r'debug\.(?:byAsSorry|skipKernelTC)(?!["\s]*(?:=|:=|:)\s*"?false\b)|fast[-_]deps', re.I)
PIN = Path(__file__).resolve().parents[1] / "lean-toolchain"


def physical_file(path):
    if not stat.S_ISREG(path.lstat().st_mode):
        raise ValueError(f"expected regular file: {path}")
    return path


def check_tree(root):
    # Caller selects the root. Reject links and special files anywhere below
    # it, including imported artifacts that the probe does not open itself.
    if root.is_symlink() or not root.is_dir():
        raise ValueError(f"expected physical directory: {root}")

    def fail(exc):
        raise exc

    for directory, dirs, files in os.walk(root, onerror=fail):
        for name in dirs:
            path = Path(directory) / name
            if path.is_symlink():
                raise ValueError(f"linked directory: {path}")
        for name in files:
            physical_file(Path(directory) / name)


@cache
def lean_binary():
    pin = PIN.read_text().strip()
    installed = subprocess.check_output(["elan", "toolchain", "list"], text=True)
    if pin not in {line.split()[0] for line in installed.splitlines() if line.strip()}:
        raise ValueError(f"preinstall {pin} before probing")
    return subprocess.check_output(["elan", "which", "lean"], text=True,
                                   env=dict(os.environ, ELAN_TOOLCHAIN=pin)).strip()

# Use the same collector as #print axioms. Restrict suffix resolution to
# declarations introduced by this module, including structure projections.
PROBE = """import Lean
import MODULE_NAME
open Lean
run_cmd
  let env ← getEnv
  let some i := env.header.moduleNames.idxOf? `MODULE_NAME
    | throwError "module missing"
  let names := env.header.moduleData[i]!.constNames
  for suffix in (REQUESTS : List String) do
    let hits := names.filter fun n =>
      n.toString == suffix || n.toString.endsWith ("." ++ suffix)
    let mut axs : Array Name := #[]
    if hits.size == 1 then
      axs ← collectAxioms hits[0]!
    IO.println ("RESULT " ++ (toJson (hits.map toString, axs.map toString)).compress)
"""


def classify(names, axioms, fast):
    if not names:
        return "import-only", "missing declaration"
    if len(names) != 1:
        return "failed", "ambiguous " + ", ".join(names)
    detail = names[0] + " [" + ", ".join(axioms) + "]"
    if "sorryAx" in axioms:
        return "sorry", detail
    if fast:
        return "failed", "fast-deps evidence"
    if set(axioms) - ALLOWED:
        return "failed", detail
    return "compiled", detail


def probe(root, module, leaves, fast, libraries=()):
    if not MODULE.fullmatch(module):
        raise ValueError("invalid module name")
    if not root.joinpath(*module.split(".")).with_suffix(".olean").is_file():
        return [("import-only", "no module artifact")] * len(leaves)
    requests = json.dumps([x["theorem"] for x in leaves], ensure_ascii=False)
    source = PROBE.replace("MODULE_NAME", module).replace("REQUESTS", requests)
    paths = [str(root), *(str(p.resolve()) for p in libraries)]
    if any(os.pathsep in path for path in paths):
        raise ValueError("search path separator in library directory")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "LeafProbe.lean"
        path.write_text(source, encoding="utf-8")
        run = subprocess.run([lean_binary(), str(path)], text=True, capture_output=True,
                             env=dict(os.environ, LEAN_PATH=os.pathsep.join(paths)), cwd=tmp)
    if run.returncode:
        print(module, run.stdout, run.stderr, file=sys.stderr)
        raise ValueError("Lean import or probe failed")
    rows = [json.loads(line[7:]) for line in run.stdout.splitlines()
            if line.startswith("RESULT ")]
    if len(rows) != len(leaves):
        raise ValueError("incomplete probe output")
    return [classify(names, axs, fast) for names, axs in rows]


def log_evidence(root):
    check_tree(root)
    fast = False
    blocked = {}
    for path in root.rglob("*"):
        if path.suffix in {".log", ".txt", ".jsonl", ".json", ".out", ".err"}:
            with path.open(errors="replace") as stream:
                for line in stream:
                    fast |= bool(FAST.search(line))
                    probe = re.match(r"probe, imports only, not compiled:\s+(\S+)", line)
                    failure = re.match(r"(\S+) rc (-?\d+)\b", line)
                    if probe:
                        blocked.setdefault(probe[1], ("import-only", "probe log"))
                    if failure and int(failure[2]):
                        blocked[failure[1]] = ("failed", "nonzero return code")
                    if (re.search(r"Exit status:\s*[1-9]|Command terminated by signal|OOM: killed", line)
                            and path.suffix == ".log"):
                        blocked[path.stem] = ("failed", "module log")
    return fast, blocked


# Match source declarations only, without interpreting examples inside comments
# or strings. This is a spelling check, not a substitute for the artifact probe.
BLOCK = re.compile(r"/-|-/")
TOKEN = re.compile(r'/-|-/|--[^\n]*|"(?:[^"\\]|\\.)*"|[^"/\\-]+|.', re.S)
DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|"
    r"unsafe|partial|nonrec)\s+)*(?:theorem|lemma|def|abbrev|structure|class|"
    r"inductive|opaque|instance)\s+([\w.']+)")
SCOPE = re.compile(r"^\s*(namespace|section|end)\b(?:\s+([\w.']+))?")


def strip_comments(text, *, keep_strings=False):
    # Nested block comments may themselves contain unmatched quotes or --.
    depth = 0
    pos = 0
    code = []
    while pos < len(text):
        if depth:
            marker = BLOCK.search(text, pos)
            if not marker:
                break
            code.append("\n" * text.count("\n", pos, marker.end()))
            depth += 1 if marker[0] == "/-" else -1
            pos = marker.end()
        else:
            token = TOKEN.match(text, pos)
            part = token[0]
            pos = token.end()
            if part == "/-":
                depth = 1
                code.append(" ")
            elif keep_strings and part.startswith('"'):
                code.append(part)
            elif part.startswith(("--", '"')):
                code.append(" " + "\n" * part.count("\n"))
            else:
                code.append(part)
    return "".join(code)


def source_names(text):
    scopes = []
    names = []
    for line in strip_comments(text).splitlines():
        scope = SCOPE.match(line)
        if scope:
            kind, name = scope.groups()
            if kind == "end":
                if scopes:
                    scopes.pop()
            else:
                scopes.append(name if kind == "namespace" else "")
        decl = DECL.match(line)
        if decl:
            name = decl[1]
            if name.startswith("_root_."):
                names.append(name[7:])
            else:
                names.append(".".join([s for s in scopes if s] + [name]))
    return names


def check_names(leaves):
    cache = {}
    skipped = mismatches = 0
    for leaf in leaves:
        sha, module, theorem = (leaf[k] for k in ("sha", "module", "theorem"))
        if not sha:
            skipped += 1
            continue
        if not re.fullmatch("[0-9a-fA-F]{4,40}", sha) or not MODULE.fullmatch(module):
            raise ValueError(f"invalid revision or module for {leaf['id']}")
        key = sha, module
        if key not in cache:
            path = "src/" + module.replace(".", "/") + ".lean"
            listing = subprocess.run(["git", "ls-tree", sha, "--", path],
                                     text=True, capture_output=True)
            if listing.returncode:
                cache[key] = "revision unavailable"
            elif not listing.stdout:
                cache[key] = "missing module"
            else:
                blob = subprocess.run(["git", "cat-file", "blob", listing.stdout.split()[2]],
                                      text=True, capture_output=True)
                cache[key] = source_names(blob.stdout) if not blob.returncode else "blob unavailable"
        names = cache[key]
        if isinstance(names, str):
            reason = names
        else:
            hits = [n for n in names if n == theorem or n.endswith("." + theorem)]
            if len(hits) == 1:
                continue
            reason = "ambiguous name" if hits else "missing declaration"
        print(leaf["id"], sha, module, theorem, reason, sep="\t")
        mismatches += 1
    print(f"{len(leaves) - skipped} recorded, {skipped} without SHA, "
          f"{mismatches} mismatches or unavailable", file=sys.stderr)
    return int(bool(mismatches))


def module_times(directory, blocked):
    """Measured process CPU and elapsed seconds, never projected DAG costs."""
    check_tree(directory)
    with (directory / "MANIFEST.tsv").open(newline="") as stream:
        manifest = list(csv.DictReader(stream, delimiter="\t"))
    times = {}
    for row in manifest:
        mod = row["module"]
        if not MODULE.fullmatch(mod) or mod in blocked or row["state"] != "build":
            continue
        trace = directory / (mod + ".trace")
        path = directory / (mod + ".log")
        if not path.is_file() or not trace.is_file() or not row["trace"]:
            continue
        if trace.read_text().strip() != row["trace"]:
            continue
        text = path.read_text(errors="replace")
        user = re.findall(r"^\s*User time \(seconds\): ([\d.]+)", text, re.M)
        system = re.findall(r"^\s*System time \(seconds\): ([\d.]+)", text, re.M)
        wall = re.findall(r"^\s*Elapsed \(wall clock\) time \([^)]+\): ([\d:.]+)", text, re.M)
        host = re.findall(r"([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys", text)
        if len(host) == 1 and not (user or system or wall):
            elapsed, u, s = map(float, host[0])
        elif len(user) == len(system) == len(wall) == 1 and not host:
            if re.findall(r"Exit status:\s*(\S+)", text) != ["0"]:
                continue
            u, s = float(user[0]), float(system[0])
            elapsed = sum(float(v) * 60**i for i, v in enumerate(reversed(wall[0].split(":"))))
        else:
            continue
        times[mod] = (f"{u+s:.2f}", f"{elapsed:.2f}")
    return times


def closure_ok(root, revision, module, theorem, fast, libraries=()):
    checker = Path(__file__).with_name("check_axiom_closure.py")
    # The existing checker imports build.py from its sibling directory.
    runner = ("import runpy,sys; from pathlib import Path; sys.argv.pop(0); "
              "sys.path.insert(0, str(Path(sys.argv[0]).parent)); "
              "runpy.run_path(sys.argv[0], run_name='__main__')")
    result = subprocess.run([sys.executable, "-I", "-B", "-c", runner, str(checker),
                             revision, module], stdout=sys.stderr)
    if result.returncode:
        return False
    status, detail = probe(root, module, [{"theorem": theorem}], fast, libraries)[0]
    print("root", module, status, detail, file=sys.stderr)
    return status == "compiled" and detail.split(" ")[0] == theorem


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checklist", type=Path)
    parser.add_argument("build", nargs="?", type=Path, help="root of the module tree and build logs")
    parser.add_argument("--check-names", action="store_true",
                        help="check source names at recorded revisions from the repo root")
    parser.add_argument("--timings", type=Path, help="buildq directory with build.out and MANIFEST.tsv")
    parser.add_argument("--closure", nargs=3, metavar=("REV", "MODULE", "FULL_NAME"),
                        help="also require a clean source closure and compiled certificate root")
    parser.add_argument("--library", type=Path, action="append", default=[],
                        help="trusted external Lean library directory (repeatable)")
    args = parser.parse_args()
    if args.check_names and (args.closure or args.timings):
        parser.error("source name mode does not take build options")
    if not args.check_names and (not args.build or not args.build.is_dir()):
        parser.error("missing build directory")
    with args.checklist.open("rb") as stream:
        leaves = tomllib.load(stream)["leaf"]
    if args.check_names:
        return check_names(leaves)
    for lib in args.library:
        check_tree(lib)
    fast, blocked = log_evidence(args.build)
    times = {}
    if args.timings:
        if not (args.timings / "build.out").is_file():
            parser.error("missing build.out")
        unsafe, extra = log_evidence(args.timings)
        fast |= unsafe
        for mod, row in extra.items():
            if mod not in blocked or row[0] == "failed":
                blocked[mod] = row
        times = module_times(args.timings, blocked)
    groups = defaultdict(list)
    for leaf in leaves:
        groups[leaf["module"]].append(leaf)
    results = {}
    for module, group in groups.items():
        try:
            if module in blocked:
                rows = [blocked[module]] * len(group)
            else:
                rows = probe(args.build.resolve(), module, group, fast, args.library)
        except (ValueError, OSError, subprocess.CalledProcessError) as exc:
            rows = [("failed", str(exc))] * len(group)
        for leaf, row in zip(group, rows, strict=True):
            results[leaf["id"]] = row
    for leaf in leaves:
        status, reason = results[leaf["id"]]
        fields = [leaf["id"], status, leaf["module"], leaf["theorem"], reason, leaf.get("sha", "")]
        if args.timings:
            fields.extend(times.get(leaf["module"], ("-", "-")))
        print(*fields, sep="\t")
    failed = any(status != "compiled" for status, _ in results.values())
    if args.closure:
        if args.closure[1] in blocked or not closure_ok(args.build.resolve(), *args.closure, fast, args.library):
            failed = True
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
