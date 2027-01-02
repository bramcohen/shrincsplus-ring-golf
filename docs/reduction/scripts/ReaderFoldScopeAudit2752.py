"""Check RA-70 against the two original Git parents. See ReaderFoldScopeAudit2752."""
from collections import Counter, defaultdict
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[3]
REVISIONS = ("7e8b574a24999f9fb3d7d6c597705b9b1317e00d",
             "9bcac41550a842d4e17a516f672f1189b9380fa9")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True)


def sources(rev, paths):
    # Read only the affected sources, without checking out either old branch.
    with subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        result = {}
        for path in paths:
            proc.stdin.write(f"{rev}:{path}\n".encode())
            proc.stdin.flush()
            meta = proc.stdout.readline().split()
            if meta[1] != b"blob":
                raise ValueError((rev, path, meta))
            text = proc.stdout.read(int(meta[2])).decode()
            assert proc.stdout.read(1) == b"\n"
            result[Path(path).stem] = text
        proc.stdin.close()
    assert proc.returncode == 0
    return result


def trace(text):
    """Record the lexical environment at each non-header line of these files."""
    scopes = [[]]
    names = [""]
    body = []
    budgets = []
    # Keep multiline comment boundaries out of the command recognizer.
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    assert "/-" not in text and "-/" not in text
    text = re.sub(r"^((?:open |variable )[^\n]*(?:\n[ \t]+[({\[][^\n]*)+)",
                  lambda m: " ".join(m[0].splitlines()), text, flags=re.M)
    for raw in text.splitlines():
        line = raw.partition("--")[0].rstrip()
        if not line or line.startswith("import "):
            continue
        if re.match(r"^(?:noncomputable section|section|namespace)\b", line):
            scopes.append([])
            names.append(line.partition(" ")[2] if line.startswith("namespace ") else "")
            if line.startswith("noncomputable"):
                scopes[-1].append("noncomputable")
        elif re.match(r"^end\b", line):
            assert len(scopes) > 1, line
            scopes.pop()
            names.pop()
        elif not line.endswith(" in") and re.match(
                r"^(open |variable |set_option |attribute \[local )", line):
            scopes[-1].append(line)
        else:
            active = [entry for layer in scopes for entry in layer]
            options = {}
            rest = []
            for entry in active:
                match = re.fullmatch(r"set_option (maxHeartbeats|maxRecDepth) (\d+)", entry)
                if match:
                    options[match[1]] = int(match[2])
                else:
                    rest.append(entry)
            budgets.append(options)
            context = (".".join(filter(None, names)),
                       tuple(x for x in rest if x.startswith("open ")),
                       tuple(x for x in rest if x.startswith("variable ")),
                       tuple(x for x in rest if x.startswith(("local ", "attribute "))),
                       tuple(sorted(x for x in rest if x.startswith(("noncomputable", "set_option ")))))
            body.append((line, context))
            if line.startswith(("local notation ", "local instance ")):
                scopes[-1].append(line)
    return body, budgets


def imports(text):
    return set(re.findall(r"^import (\S+)", text, re.M))


def audit(rev):
    paths = git("diff", "--name-only", rev + "^", rev).splitlines()
    assert all(p.startswith("src/") and p.endswith(".lean") for p in paths)
    before, after = (sources(r, paths) for r in (rev + "^", rev))
    groups = defaultdict(list)
    for mod, text in after.items():
        stub = re.fullmatch(r"import (\w+)\s*", text)
        host = stub[1] if stub else mod
        groups[host].append(mod)
    edges = defaultdict(set)
    for row in git("grep", "-E", "^import Uniform2754", rev + "^", "--", "src/*.lean").splitlines():
        _, path, line = row.split(":", 2)
        edges[line.split()[1]].add(Path(path).stem)
    counts = Counter()
    # Same continuation as the broken green copy, with the command keyword
    # removed. The witness must change the trace even though the binders remain.
    if rev == REVISIONS[0]:
        gap = after["Uniform2754ChainRepairGapPackage"]
        binder = "variable {w : Path} {S T : Finset X} {M : ℚ} {g : Status} {r : Choice}"
        assert gap.count(binder) == 1
        assert trace(gap)[0] != trace(gap.replace(binder, "    " + binder.removeprefix("variable ")))[0]
    for host, members in groups.items():
        assert host in members, host
        assert all(m.startswith("Uniform2754") for m in members)
        actual, limits = trace(after[host])
        expected = {m: trace(before[m]) for m in members}
        counts["lines"] += len(actual)
        order = []
        while actual:
            choices = [m for m, (rows, _) in expected.items()
                       if rows and actual[:len(rows)] == rows]
            assert len(choices) == 1, (host, choices, actual[0][0], order)
            name = choices[0]
            rows, previous = expected.pop(name)
            for a, b in zip(previous, limits[:len(rows)], strict=True):
                for key in ("maxHeartbeats", "maxRecDepth"):
                    if a.get(key) != b.get(key):
                        counts[key] += 1
                        assert key in b and (key not in a or a[key] < b[key]), (name, key, a, b)
                        if key not in a:
                            counts["new_" + key] += 1
            actual = actual[len(rows):]
            limits = limits[len(rows):]
            order.append(name)
        assert not expected and not limits and order[-1] == host
        group = set(members)
        incoming = Counter()
        ext = set()
        seen = set()
        for name in order:
            deps = imports(before[name])
            assert (deps & group) <= seen, (name, deps)
            incoming.update(deps & group)
            ext.update(deps - group)
            seen.add(name)
        assert ext == imports(after[host]), host
        for name in members:
            if name != host:
                assert incoming[name] in (1, 2)
                assert not edges[name] - seen, (name, edges[name] - seen)
                assert len(edges[name]) == incoming[name]
                if incoming[name] == 2:
                    print(name, "->", host, "imported by", *sorted(edges[name]))
        counts["internal"] += incoming.total()
    print(rev[:10], len(paths), len(groups), counts["internal"], counts["lines"],
          counts["maxHeartbeats"], counts["maxRecDepth"],
          counts["new_maxHeartbeats"], counts["new_maxRecDepth"])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for rev in REVISIONS:
        audit(rev)
