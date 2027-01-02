"""Replay RA-70 on the exact parent and child sources. No Lean invocation."""
from collections import Counter, defaultdict
import re
import subprocess

PINS = (
    "7e8b574a24999f9fb3d7d6c597705b9b1317e00d",
    "9bcac41550a842d4e17a516f672f1189b9380fa9",
)
LIMITS = {"maxHeartbeats", "maxRecDepth"}


def git(*args):
    return subprocess.check_output(["git", *args], text=True)


def sources(pin):
    paths = git("diff", "--name-only", pin+"^", pin).splitlines()
    before, after = {}, {}
    with subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        for ref, data in ((pin+"^", before), (pin, after)):
            for path in paths:
                assert re.fullmatch(r"src/Uniform2754\w+\.lean", path)
                proc.stdin.write(f"{ref}:{path}\n".encode())
                proc.stdin.flush()
                _, kind, size = proc.stdout.readline().split()
                assert kind == b"blob"
                data[path[4:-5]] = proc.stdout.read(int(size)).decode()
                assert proc.stdout.read(1) == b"\n"
        proc.stdin.close()
    assert proc.returncode == 0
    return before, after


def body(source):
    # Recognize only the column-zero commands used in these two diffs.
    # Local options ending in "in" stay in the text they govern.
    stack, names, bindings, options, rows = [], (), (), {}, []
    noncomp = False
    for line in source.splitlines():
        if not line.strip() or line.startswith("import "):
            continue
        if line.startswith("namespace ") or line in ("section", "noncomputable section"):
            stack.append((names, bindings, options.copy(), noncomp))
            names += (line.split()[1] if line.startswith("namespace ") else "",)
            noncomp |= line == "noncomputable section"
        elif line == "end" or line.startswith("end "):
            assert line == ("end " + names[-1]).rstrip(), line
            names, bindings, options, noncomp = stack.pop()
        elif line.startswith("set_option ") and not line.endswith(" in"):
            _, key, value = line.split()
            options[key] = value
        elif line.startswith("open "):
            assert not line.endswith(" in")
            bindings += (line,)
        else:
            if line.startswith(("variable ", "local ", "include ", "omit ", "attribute ")):
                bindings += (line,)
            context = (line, tuple(filter(None, names)), bindings, noncomp,
                       sorted((k, v) for k, v in options.items() if k not in LIMITS))
            rows.append((context, {k: int(v) for k, v in options.items() if k in LIMITS}))
    assert not stack
    return rows


def imports(source):
    return re.findall(r"^import ([\w.]+)$", source, re.M)


def check_graph(pin, before, after, groups):
    # Collect reverse edges even for files outside the intended roots.
    graph = defaultdict(set)
    for line in git("grep", "-E", "^[[:space:]]*((public|meta) +)*import +",
                    pin+"^", "--", "src/*.lean").splitlines():
        _, path, text = line.split(":", 2)
        mod = path[4:-5].replace("/", ".")
        graph[mod].update(text.split("import ", 1)[1].split("--")[0].split())
    for m in before:
        assert graph[m] == set(imports(before[m])), m
    moved = before.keys() - groups.keys()
    incoming = defaultdict(set)
    for mod, deps in graph.items():
        for dep in deps & moved:
            incoming[dep].add(mod)
    print("parents", sorted(Counter(len(incoming[m]) for m in moved).items()))
    for host, members in groups.items():
        for m in members - {host}:
            assert incoming[m] and incoming[m] <= members, (m, incoming[m])
    for m, s in after.items():
        graph[m] = set(imports(s))
    for host in groups:
        seen = set()
        todo = list(graph[host])
        while todo:
            m = todo.pop()
            if m in seen:
                continue
            assert m != host and m not in moved
            seen.add(m)
            todo.extend(graph.get(m, ()))


def check(pin):
    before, after = sources(pin)
    groups = defaultdict(set)
    for mod, source in after.items():
        host = mod
        if len(source.splitlines()) == 1:
            host, = imports(source)
            assert host in after and host != mod
        groups[host].add(mod)
    print(pin, "files", len(before), "hosts", len(groups))
    print("bytes", *(sum(len(s.encode()) for s in data.values()) for data in (before, after)),
          "stubs", sum(len(s.encode()) for m, s in after.items() if m not in groups))
    check_graph(pin, before, after, groups)
    stats = Counter()
    for host, members in groups.items():
        assert host in members
        deps = {d for m in members for d in imports(before[m])}
        assert deps - members == set(imports(after[host])), host
        rows = body(after[host])
        positions = {}
        for mod in sorted(members):
            old = body(before[mod])
            # Private identifiers must not gain occurrences in sibling text.
            for name in re.findall(r"^private (?:theorem|lemma|def) (\w+)", before[mod], re.M):
                word = re.compile(r"\b" + name + r"\b")
                assert len(word.findall(before[mod])) == len(word.findall(after[host]))
                stats["private"] += 1
            keys = [key for key, _ in old]
            start, = [i for i, (key, _) in enumerate(rows) if key == keys[0]
                      and [k for k, _ in rows[i:i+len(old)]] == keys]
            positions[mod] = start, start + len(old)
            for (_, x), (_, y) in zip(old, rows[start:start+len(old)], strict=True):
                stats["lines"] += 1
                if x != y:
                    stats["changed limits"] += 1
                    for key, value in x.items():
                        assert 0 < value <= y[key], (host, mod, key, x, y)
                    assert all(v > 0 for v in y.values())
        offset = 0
        for left, right in sorted(positions.values()):
            assert left == offset
            offset = right
        assert offset == len(rows)
        for m in members:
            for dep in imports(before[m]):
                if dep in members:
                    assert positions[dep][1] <= positions[m][0]
                    stats["internal imports"] += 1
    print(sorted(stats.items()))


if __name__ == "__main__":
    for pin in PINS:
        check(pin)
