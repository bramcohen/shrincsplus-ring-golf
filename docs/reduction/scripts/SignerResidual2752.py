"""Additional terminal theorem candidates under the single-version source overlay."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from SignerTerminal2752 import PUBLIC, REPORT, WORD, blocks, read_blobs, ROOT
from SignerSpacing2752 import DIRECT, ALIASES, TOKENS

manifest, terminal, names = map(Path, sys.argv[1:4])
for path, digest in [
        (manifest, 'a7ccdeff471d087ecff867fe29232732b3f3d423860b73d6f26ee9b54d75e4ce'),
        (terminal, '923ba86ba9394f26957c3773fd09bfa01d680a3fd5483eca8314f0ad3b43ede1'),
        (names, '327ca0f3daa4748a103daec05655318653712703dabecf403faaf94c6268e50d')]:
    assert sha256(path.read_bytes()).hexdigest() == digest
labels = {n: short for line in names.read_text().splitlines() if line.startswith('label ')
          for _, m, n, short, count in [line.split()]}
prior = {(m, int(j), name) for line in terminal.read_text().splitlines()
         if line.startswith('candidate\t') for _, _, m, j, name, *_ in [line.split()]}
protected = set((HERE / 'SignerBypass2752.txt').read_text().split())
protected.update(['SignLogOwnerComplete2752', 'SignCallFloor2752', 'SignLogBootComplete2752',
                  'SignLogCapLocalWitness2752', 'SignLogA5Rows2752', 'Top2752ScanTip',
                  'Top2752ScanAnyMode', 'Top2752ScanPair', 'Top2752ScanPairIdx',
                  'SignLowerRange', 'SignLogHeapRange2752'])
for ref in ('8b8208eba', '32769899c'):
    table = subprocess.check_output(['git', 'show', ref + ':docs/reduction/StepCensusA52752.md'],
                                    cwd=ROOT).decode()
    for line in table.splitlines():
        if line.startswith('| 7') and '.lean' in line.split('|')[8]:
            protected.add(line.split('|')[8].split()[2][:-5])
rows = {oid: (role, m) for line in manifest.read_text().splitlines()
        for role, m, oid, n in [line.split()]}
modules = {m for role, m in rows.values()}
counts = Counter()
candidates = {}


def compact(body):
    text = DIRECT.sub(lambda m: ALIASES[TOKENS[m[1]]], body)
    text = WORD.sub(lambda m: labels.get(m[0], m[0]), text)
    return len(''.join(text.split()).encode())


data = {rows[oid][1]: text for oid, text in read_blobs(rows)}
sys.path.insert(0, str(ROOT / 'tools'))
from build import header_imports
deps = {m: set(header_imports(s)) & modules for m, s in data.items()}
for m, d in [('SignDirectList2752', 'Uniform2752CarryPath'),
             ('Uniform2752JoinLeafFlags', 'Uniform2752JoinLeafBuild'),
             ('Uniform2752KeygenPrefix', 'HT3LaunchCallTrace'),
             ('SignLogA5TraceBound2752', 'HT3LaunchCallTrace'),
             ('SignLogHT3LeafPart2752', 'HT3LaunchCallTrace')]:
    if m in deps and d in deps:
        deps[m].add(d)
todo = ['SignLogOwnerComplete2752', 'SignCallFloor2752',
        'SignLogBootComplete2752', 'SignLogCapLocalWitness2752']
seen = set()
while todo:
    m = todo.pop()
    if m in seen or m == 'SignLogRetainedIssue2752':
        continue
    seen.add(m)
    todo.extend(deps[m])
retained = {m for role, m in rows.values() if role != 'extra'} - seen - set((HERE / 'SignerBypass2752.txt').read_text().split())
print('retained-without-prior-exclusions', len(retained), sum(len(data[m].encode()) for m in retained))
protected.update(retained)
loop = 'Top2752ScanLoopB'
protected.add(loop)
clients = {loop}
while True:
    more = {m for m in deps if deps[m] & clients} - clients
    if not more:
        break
    clients.update(more)
drop = [(53, 63), (71, 89), (115, 124), (127, 177), (223, 420)]
loop_lines = data[loop].splitlines(keepends=True)
deleted = ''
for begin, end in drop:
    deleted += ''.join(loop_lines[begin-1:end-1])
    loop_lines[begin-1:end-1] = ['\n'] * (end-begin)
for m in clients:
    text = ''.join(loop_lines) if m == loop else data[m]
    text = re.sub(r'/-.*?-/|--[^\n]*|^#print [^\n]*', '', text, flags=re.S | re.M)
    assert not set(WORD.findall(text)) & {
        'Held', 'LoopOut', 'Claim0', 'ClaimH', 'claim0_all', 'claimH_all', 'claim0_of',
        'claimH_of', 'full_exit', 'own_not_writes'}, m
cleaned = re.sub(r'/-.*?-/|--[^\n]*', '', deleted, flags=re.S)
print('narrow', len(clients)-1, compact(cleaned), compact(cleaned)-2048)

for oid, (role, m) in rows.items():
    src = data[m]
    orig = src.splitlines(keepends=True)
    for name, start, body in blocks(orig.copy()):
        if (m, start, name) in prior:
            prior.remove((m, start, name))
            for i in range(start-1, start-1+len(body.splitlines())):
                orig[i] = '\n'
    text = ''.join(orig)
    # Preserve line numbers. Leave nested or unbalanced comment files intact.
    plain = re.sub(r'^/-(?:(?!/-|-/).)*?-/[ \t]*$', lambda h: '\n'*h[0].count('\n'),
                   text, flags=re.S | re.M)
    if '/-' in plain or '-/' in plain:
        counts.update(WORD.findall(text))
        continue
    lines = plain.splitlines(keepends=True)
    for line in lines:
        if not REPORT.fullmatch(line):
            counts.update(WORD.findall(line))
    if role == 'extra' or m in protected:
        continue
    for name, start, body in blocks(lines):
        if body not in text or PUBLIC.search(name):
            continue
        candidates[m, start, name] = body

assert not prior
extra = set()
for ref in ('339386afd', 'a2a21a3d0', '7861ba0a8'):
    files = subprocess.check_output(['git', 'ls-tree', '-r', ref, 'src'], cwd=ROOT).decode()
    for line in files.splitlines():
        meta, path = line.split('\t')
        if path.endswith('.lean') and path[4:-5].replace('/', '.') not in modules:
            extra.add(meta.split()[2])
sought = {name for _, _, name in candidates}
for _, src in read_blobs(extra - rows.keys()):
    sought.difference_update(WORD.findall(src))

print('outside', len(extra - rows.keys()))
step = total = number = 0
while True:
    picked = sorted(k for k in candidates if k[2] in sought and counts[k[2]] == 1)
    if not picked:
        break
    step += 1
    subtotal = 0
    for key in picked:
        body = candidates.pop(key)
        counts.subtract(WORD.findall(body))
        cost = compact(body)
        print('candidate', step, *key, cost, sep='\t')
        subtotal += cost
    total += subtotal
    number += len(picked)
    print('round', step, len(picked), subtotal)
print('total', number, total, total//2)
