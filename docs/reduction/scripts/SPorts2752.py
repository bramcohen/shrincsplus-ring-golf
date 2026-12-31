"""List S source ports and every internal import edit against fixed main."""
import hashlib
import json
import re
import sys
from collections import Counter
from pathlib import Path

root = Path(sys.argv[1])
def read(name, digest):
    data = (root / name).read_bytes()
    assert hashlib.sha256(data).hexdigest() == digest
    return data.decode().splitlines()

sources = read('sources.tsv', 'dff04be9cc5a80078c49c4268723dd0c48ae72cff7c0088800e99268a2b0b2ab')
headers = read('headers', 'f8631ad3962f2c30b27a8eefc0d4eea8337a280b5f0735bdd1595489305bc24a')
graph = read('graph.tsv', 'e926aea76d2a81cb516b8241fb8d4cf8cab6ecbd74ca9e7223985ee68f9ce5fc')
ledger = read('redirects.tsv', 'b015389242554292d940aec9436f35c6af95b2e8bf09d31a77696f3b0bc5766a')
sizes = read('sizes.tsv', '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13')
target = {n: set(ds) for n, *ds in map(str.split, graph)}
size = {n: int(b) for n, b, _ in map(str.split, sizes[1:])}
moves = {(n, d): t for n, d, t, _ in map(str.split, ledger[1:])}
external = set('VCVio RiscvZkvm Mathlib Lean Init Std Batteries Aesop Qq Plausible ProofWidgets ImportGraph LeanSearchClient ShrincsGolf ShrincsGolfCandidate'.split())
scale = 'Uniform2754RimArithmeticScale'
generator = '315d20a4c3fd2e91085b340eaacfafb9e81ff30a'
counts = Counter()
print('target action evidence branch ref source blob mainBlob Sbytes theoremTokens prints placeholderTokens old new'.replace(' ', '\t'))
for line, header in zip(sources, headers, strict=True):
    n, ref, path = line.split()
    module, blob, main, length, deps, proofs, prints, holes = json.loads(header)
    assert n == module
    branch = 'bramcohen/astra-w23-shrink'
    action = 'ADD' if main == '-' else 'KEEP' if blob == main else 'RECONCILE'
    if ref.startswith('cae8'):
        branch = 'bramcohen/w2-a5-integrate'
    elif ref == '6263f64d0':
        branch, ref = 'bramcohen/astra-w23-product', '6263f64d0bab010f015a326d050f72f4b62a9686'
    elif ref == 'generated':
        action, ref = 'GENERATE', generator
        if 'DoneClosed' in n:
            action += '+EXPORT'
    elif ref == 'recovered-src':
        branch, action = 'private', 'RECOVER'
    def emit(task, evidence, old='-', new='-'):
        counts[task] += 1
        print(n, task, evidence, branch, ref, path, blob, main, size[n], proofs, prints, holes, old, new, sep='\t')
    if action != 'KEEP':
        emit(action, 'inspect' if holes else 'proof-source' if proofs else 'source')
    if action == 'GENERATE+EXPORT':
        length -= 2 * len('.WidthReplay')
    seen = set()
    for d in deps:
        if d.split('.')[0] in external:
            continue
        if (n, d) in moves:
            task, t = 'REDIRECT', moves.pop((n, d))
        elif re.fullmatch(r'Uniform2754PairedLowRun\d+Done', d):
            task, t = 'WIDTH', d.replace('LowRun', 'LowWidthRun') + 'Closed2752'
        elif d.startswith(scale) and d not in target[n]:
            t = scale + ('Bank' if d.startswith(scale + 'Bank') else 'Job') + 'Interface2752'
            task = 'DROP' if t in seen else 'SCALE'
        elif d.endswith('Closed2752') and d[:-10] in target[n] and d not in target[n]:
            task, t = 'RENAME', d[:-10]
        else:
            t = d
        if d != t:
            if task != 'RENAME':
                length += -len(d) - 8 if task == 'DROP' else len(t) - len(d)
            emit(task, 'check-bridge', d, '-' if task == 'DROP' else t)
        seen.add(t)
    assert length == size[n], n
    assert seen == target[n], (n, seen ^ target[n])
assert not moves and len(target) == len(headers) == 8695
print(counts, file=sys.stderr)
