"""Report candidate proof leaves. Run from repository root with S directory as argument."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

directory = Path(sys.argv[1])
sizes = {m: int(n) for m, n, _ in map(str.split, (directory / "sizes.tsv").read_text().splitlines()[1:])}
for m, _, _, delta in map(str.split, (directory / "redirects.tsv").read_text().splitlines()[1:]):
    sizes[m] -= int(delta)

skip_module = re.compile(
    "FinalP|Product|RimArithmetic|Ordinary|PairedLow|Outside|Transport|ChainRadius|Alias29Contacts|"
    "High|Verif|Load|Alias29Check|ChainRim|Alias29Eval|Alias29Cached|Image|Nonce|Sign|Salt|"
    "Interior|ShrinkTrim|Ledger|Remaining|Limit|Security|Alias29Sections|MorePairs|ColumnsTBoundsCells|"
    "Final|Root|Close|Finish|Top|Bounds|End|Seal|Completeness|Exact|Counter|Audit|Spec|Wrapper|Proof|"
    "Run|Test|Main|Cap"
)
skip_name = re.compile(
    "security|secure|close|bound$|finish|funded|budget|terminal|complete|sound|proof|spec|correct|"
    "nonvacu|nonzero|_test|example|_main|final|audit|actual|_run", re.I
)
token = re.compile(r"[\w']+")
proof = re.compile(r"^(?:private )?(?:theorem|lemma) ([a-zA-Z][a-zA-Z0-9_]{7,}) (.*?)(?=^\S|\Z)", re.M | re.S)
seen = set()
counts = Counter()
chosen = {}
sources = {}
for rev in ("cae8a714ff", "315d20a4c", "6263f64d0"):
    tree = subprocess.check_output(["git", "ls-tree", "-l", rev + ":src"], text=True)
    blobs = {}
    for line in tree.splitlines():
        fields = line.split()
        if len(fields) != 5 or not fields[4].endswith(".lean"):
            continue
        _, _, oid, n, path = fields
        name = path[:-5]
        if oid not in seen:
            blobs[oid] = int(n)
        if sizes.get(name) == int(n) and not skip_module.search(name):
            chosen.setdefault(name, oid)
    seen.update(blobs)
    batch = subprocess.check_output(["git", "cat-file", "--batch"],
                                    input="".join(b + "\n" for b in blobs).encode())
    keep = set(chosen.values())
    pos = 0
    for oid, n in blobs.items():
        start = batch.index(b"\n", pos) + 1
        assert batch[pos:start] == f"{oid} blob {n}\n".encode()
        source = batch[start:start+n].decode()
        pos = start + n + 1
        counts.update(token.findall(re.sub(r"^#print axioms [\w.']+ *$", "", source, flags=re.M)))
        if oid in keep:
            sources[oid] = source
    assert pos == len(batch)

assert len(set(chosen.values())) == len(chosen)
pending = {}
for module, oid in sorted(chosen.items()):
    source = sources[oid]
    for match in proof.finditer(source):
        name, text = match[1], match[0].rstrip()
        if skip_name.search(name) or ":=" not in text:
            continue
        if any(x in text for x in ("/-", "-/", "--", chr(96), "#", '"')):
            continue
        if source[:match.start()].rstrip().endswith(("in", "]", "-/")):
            continue
        pending[module, name] = text

digest = sha256()
gross = net = total = 0
while True:
    leaves = [key for key in pending if counts[key[1]] == 1]
    if not leaves:
        break
    print("round", len(leaves))
    for module, name in leaves:
        text = pending.pop((module, name))
        counts.subtract(token.findall(text))
        n = len(text.encode())
        short = re.sub(r"[A-Za-z][A-Za-z_0-9]{6,}", "xxxx", text)
        k = len("".join(short.split()).encode())
        record = f"{module} {name} {n} {k}"
        print(record)
        digest.update((record + "\n").encode())
        gross += n
        net += k
        total += 1
print(len(seen), len(chosen), total, gross, net, digest.hexdigest())
