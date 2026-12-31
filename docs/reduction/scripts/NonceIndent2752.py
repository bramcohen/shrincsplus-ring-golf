"""Count leading spaces on declaration continuations. No source writes."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from subprocess import Popen, PIPE
import subprocess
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

projection = Path(sys.argv[2])
skip = set(Path(sys.argv[3]).read_text().split()) if len(sys.argv) > 3 else set()
block = re.compile(rb'^/-((?:(?!/-|-/).)*?)-/[ \t]*\n', re.S | re.M)
decl = re.compile(rb'^(?:(?:private|noncomputable|protected) )*(theorem|lemma|def|abbrev|structure|inductive) [^\n]*(?:\n [^\n]*)*', re.M)


def screen(group, sources):
    changes = Counter()
    kinds = Counter()
    for m, src in sources.items():
        if m in skip:
            continue
        clean = block.sub(b'\n', src)
        if any(k in clean for k in (b'/-', b'-/', b'"', b'\t')):
            continue
        for hit in decl.finditer(clean):
            chunk = hit[0]
            if any(k in chunk for k in (b'--', b'\x60', '«'.encode())):
                continue
            offsets = [len(l)-len(l.lstrip(b' ')) for l in chunk.splitlines()[1:] if l.strip()]
            ranks = {n:i for i,n in enumerate(sorted(set(offsets)), 1)}
            delta = sum(n-ranks[n] for n in offsets)
            if delta:
                changes[m] += delta
                kinds[hit[1]] += delta
    costs = sorted(changes.values(), reverse=True)
    print(group, len(sources), len(costs), sum(costs), sum(costs[250:]), kinds)


screen('supplier', files)
s=projection
assert sha256((s/'sizes.tsv').read_bytes()).hexdigest() == '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13'
assert sha256((s/'redirects.tsv').read_bytes()).hexdigest() == 'b015389242554292d940aec9436f35c6af95b2e8bf09d31a77696f3b0bc5766a'
sizes={m:int(v) for m,v,l in (r.split('\t') for r in (s/'sizes.tsv').read_text().splitlines()[1:]) if l=='src'}
for r in (s/'redirects.tsv').read_text().splitlines()[1:]:
    m,_,_,d=r.split('\t')
    if m in sizes:sizes[m]-=int(d)
base='cae8a714ff12afbe5e04d2c7ca754b8be88a2c0f'
tree={}
residual=set()
for l in subprocess.check_output(['git','ls-tree','-l',base+':src'],text=True).splitlines():
    meta,path=l.split('\t')
    m=path[:-5]
    if not path.endswith('.lean') or m not in sizes or int(meta.split()[3])!=sizes[m]:continue
    tree[m]=meta.split()[2]
    short=re.sub('^Uniform275[24]','',m)
    if re.match('FinalP|ProductScalar|RimArithmetic|Ordinary|PairedLow|Outside|Transport|ChainRadius|Alias29Contacts|High|Verif|Load|Alias29Check|ChainRim|Alias29Eval|Alias29Cached|Image',short):continue
    if re.search('Salt|Alias29Blocks|Alias29Sections|Image|Interior|Product|Early34|Exact78|Fresh28|Nonce',m):continue
    if re.match("ShrinkTrim|Sign|Uniform2754(Final|.*Ledger|Remaining|Limited|ChainBins|Replay|Certified)",m):continue
    residual.add(m)

assert len(residual) == 2565 and not residual.intersection(files)
sources = {}
with Popen(["git", "cat-file", "--batch"], stdin=PIPE, stdout=PIPE) as p:
    for m in sorted(residual):
        p.stdin.write((tree[m]+"\n").encode())
        p.stdin.flush()
        assert int(p.stdout.readline().split()[2]) == sizes[m]
        sources[m] = p.stdout.read(sizes[m])
        assert p.stdout.read(1) == b"\n"
    p.stdin.close()
screen('S', sources)
