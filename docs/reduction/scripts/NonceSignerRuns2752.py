"""Price consecutive namespace groups in the frozen signer order."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from subprocess import Popen, PIPE
import sys
import re

manifest = Path(sys.argv[1]).read_bytes()
assert sha256(manifest).hexdigest() == "a7ccdeff471d087ecff867fe29232732b3f3d423860b73d6f26ee9b54d75e4ce"
files = {}
with Popen(["git", "cat-file", "--batch"], stdin=PIPE, stdout=PIPE) as p:
    for row in manifest.decode().splitlines():
        role, name, oid, n = row.split()
        if role == "extra":
            continue
        p.stdin.write((oid+"\n").encode())
        p.stdin.flush()
        assert p.stdout.readline().decode().split() == [oid, "blob", n]
        files[name] = p.stdout.read(int(n))
        assert p.stdout.read(1) == b"\n"
    p.stdin.close()
assert len(files) == 2077 and sum(map(len, files.values())) == 11583518

order = Path(sys.argv[2]).read_bytes()
assert sha256(order).hexdigest() == "de5afe7718468d6440280763fea42531db5e17733a00855ca9300b0488194315"
windows = [line.split()[1:] for line in order.decode().splitlines()]
assert Counter(m for w in windows for m in w) == Counter(files.keys())
skip = set(Path(sys.argv[3]).read_text().split()) if len(sys.argv) > 3 else set()
assert skip <= files.keys()
block = re.compile(rb"^/-((?:(?!/-|-/).)*?)-/[ \t]*\n", re.S | re.M)


def prefix(src):
    lines = [l for l in block.sub(b"\n", src).splitlines(True) if l.strip()]
    while lines and lines[0].startswith(b"import "):
        lines.pop(0)
    if not lines or not re.fullmatch(rb"namespace [A-Za-z0-9_.]+\n", lines[0]):
        return []
    end = b"end " + lines[0].split()[1]
    if lines[-1] != end + b"\n":
        return []
    out = [lines[0]]
    for line in lines[1:-1]:
        if re.fullmatch(rb"open [\w.() ]+\n", line) and line.count(b"(") == line.count(b")"):
            out.append(line)
        elif re.fullmatch(rb"set_option (maxRecDepth|maxHeartbeats) [0-9]+\n", line):
            out.append(line)
        elif line == b"set_option autoImplicit false\n":
            out.append(line)
        else:
            break
    return out


for cap in (5, 10, 20):
    totals = Counter()
    for window in windows:
        rows = [prefix(files[m]) for m in window if m not in skip]
        dp = [(0,0,0)]
        for i, head in enumerate(rows):
            best = dp[-1]
            shared = head
            for j in range(i-1, max(-1, i-cap), -1):
                n = 0
                for x,y in zip(shared, rows[j]):
                    if x != y:
                        break
                    n += 1
                shared = shared[:n]
                if not shared:
                    break
                gross = (i-j)*(sum(len(l) for l in shared if l != b"set_option autoImplicit false\n")+len(shared[0])-6)
                cost = 12*(i-j+2)
                saved, runs, members = dp[j]
                best = max(best, (saved+gross-cost, runs+1, members+i-j+1))
            dp.append(best)
        totals.update(dict(zip(["net", "runs", "members"], dp[-1])))
    print(cap, totals)
