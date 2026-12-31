"""Screen pinned sources for rewrite opportunities and allocate a conditional paper reserve."""
from collections import Counter, defaultdict
from contextlib import redirect_stdout
from hashlib import sha1, sha256
from io import StringIO
from pathlib import Path
import json
import re
import runpy
import sys

p = Path(sys.argv[1])
detail = '--rows' in sys.argv
sys.argv = sys.argv[:2]
with redirect_stdout(StringIO()):
    model = runpy.run_path(str(Path(__file__).with_name('ResidualMix2752.py')))
cost, raw, family, kind = (model[k] for k in ('cost','raw','family','kind'))
main = (p/'main-files').read_bytes()
assert sha256(main).hexdigest() == '0093e81bc5fb4058efed1557cb06bc90d7a1ec42f79338beeccb1de63d338168'
blobs = {s[:-5]:b for _,_,b,s in map(str.split,main.decode().splitlines()) if s.endswith('.lean')}
sources = {n:(k,b) for n,k,b,z,_ in map(json.loads,open(p/'all-commands'))}
totals = Counter()
split = Counter()
files = defaultdict(list)
for n in sorted(cost.keys() & raw.keys()):
    if kind(n) != 'hand':
        continue
    k,b = sources[n]
    split['main' if blobs.get(n)==b else k] += cost[n]
    totals[family(n)] += cost[n]
    files[family(n)].append(n)
print(split, sum(split.values()))
assert sum(split.values()) == 31455129
decl = re.compile(r"^(?P<priv>private +)?(?:noncomputable +)?(?P<kind>theorem|lemma|def|abbrev) +(?P<name>[A-Za-z_][\w']*)(?=[\s:({])",re.M)
counts = Counter()
declarations = Counter()
for n,(_,b) in sources.items():
    data = (p/'hand-src'/(n+'.lean')).read_bytes()
    assert sha1(b'blob %d\0'%len(data)+data).hexdigest() == b
    t = data.decode()
    counts.update(re.findall(r"[\w']+",t))
    declarations.update(m['name'] for m in decl.finditer(t))
for f,v in totals.most_common(10):
    seen = set()
    gains = Counter()
    for n in files[f]:
        data = (p/'hand-src'/(n+'.lean')).read_bytes()
        assert sha1(b'blob %d\0'%len(data)+data).hexdigest() == sources[n][1]
        t = re.sub(r'/-.*?-/|--[^\n]*|"(?:[^"\\]|\\.)*"', ' ', data.decode(), flags=re.S)
        tokens = Counter(re.findall(r"[\w']+",t))
        names = Counter(m['name'] for m in decl.finditer(t))
        g = Counter()
        serial = 0
        for m in decl.finditer(t):
            name = m['name']
            if names[name] != 1:
                continue
            if declarations[name]==1 and len(name)>8:
                g['wide'] += (len(name.encode())-5)*tokens[name]
            if m['priv'] and len(name)>8:
                while 'v'+str(serial) in tokens:
                    serial += 1
                g['rename'] += (len(name.encode())-1-len(str(serial)))*tokens[name]
                serial += 1
            if m['kind'] not in ('theorem','lemma'):
                continue
            end = t.find('\n',m.end())
            while end>=0 and t[end+1:end+2] in (' ','\t','\n'):
                end = t.find('\n',end+1)
            block = t[m.end():end if end>=0 else len(t)]
            header,sep,proof = block.partition(':= by')
            if not sep:
                continue
            if declarations[name]==1 and counts[name]==2:
                g['single'] += max(0,len((m[0]+header).encode())-24)
            if m['priv'] and tokens[name]==2:
                g['inline'] += max(0,len((m[0]+header).encode())-24)
            key = (' '.join(header.split()),' '.join(proof.split()))
            if key in seen:
                g['repeat'] += max(0,len(key[1].encode())-32)
            seen.add(key)
        for k,b in g.items():
            gains[k] += b*cost[n]//raw[n]
            gains['raw'+k] += b
    print(f,v,*[gains[h+k] for h in ('','raw') for k in ('rename','inline','repeat','wide','single')])

paper = {}
for line in Path(__file__).parents[1].joinpath('StepCensus2752.md').read_text().splitlines():
    r = line.strip('| ').split(' | ')
    if len(r)<8 or r[3]!='4':
        continue
    m = re.search(r' · FS (\S+) (\d+) B /',r[7])
    if m and not m[1].startswith('Z'):
        paper[r[0]] = (int(m[2]),m[1])
print(len(paper),sum(b for b,_ in paper.values()))
assert len(paper)==2120 and sum(b for b,_ in paper.values())==2762287
reserve = 2**21
cap = reserve//len(paper)
print('cap',cap,'unused',reserve-cap*len(paper),'cut',58155384-cost['Unwritten']+reserve-2**25)
large = Counter()
for k,(b,code) in sorted(paper.items(),key=lambda item:-item[1][0]):
    if b>=4*cap:
        large[code]+=1
    if detail or b>=4*cap:
        print(k,b,cap,code)
print(large,sum(large.values()))
