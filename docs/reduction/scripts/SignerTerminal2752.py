"""Read a frozen --manifest and price terminal signer theorems without changing source."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
WORD = re.compile(r"[\w']+")
DECL = re.compile(r"^(?:private )?(?:lemma|theorem) (?:[\w']+\.)*([a-zA-Z][a-zA-Z0-9_]{4,})\s")
PUBLIC = re.compile('security|complete|admission|certificate|images|reader|root|supplier|budget|'
                    'physical|installed|witness|floor|termination|moment|compression|goal|axiom|calls|rate|evidence|signature|cycle|issue|verify|priced|cover|of_boot', re.I)
REPORT = re.compile(r"^#print axioms [\w'.]+\s*$")


def blocks(lines):
    for j, line in enumerate(lines):
        match = DECL.match(line)
        if not match or PUBLIC.search(match[1]):
            continue
        prev = j-1
        while prev >= 0 and not lines[prev].strip():
            prev -= 1
        if prev >= 0 and (lines[prev].rstrip().endswith((' in', ']', '-/')) or
                          lines[prev].startswith(('include ', 'omit ', '@'))):
            continue
        k = j+1
        while k < len(lines) and (not lines[k].strip() or lines[k].startswith(' ')):
            k += 1
        if k < len(lines) and lines[k].startswith(('|', 'where', 'termination', 'decreasing')):
            continue
        body = ''.join(lines[j:k]).rstrip()
        if ':=' not in body or any(t in body for t in ('/-', '-/', '--', '"', '#', ' where')):
            continue
        yield match[1], j+1, body


def inventory(ref):
    raw = subprocess.check_output(['git', 'ls-tree', '-r', ref, 'src'], cwd=ROOT)
    return {row.split()[2].decode() for row in raw.splitlines() if row.endswith(b'.lean')}


def read_blobs(ids):
    with subprocess.Popen(['git', 'cat-file', '--batch'], cwd=ROOT, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as git:
        for blob in sorted(ids):
            git.stdin.write((blob + '\n').encode())
            git.stdin.flush()
            oid, kind, n = git.stdout.readline().split()
            assert oid.decode() == blob and kind == b'blob'
            data = git.stdout.read(int(n))
            assert git.stdout.read(1) == b'\n'
            yield blob, data.decode()
        git.stdin.close()


def run(manifest):
    raw = manifest.read_bytes()
    assert sha256(raw).hexdigest() == 'a7ccdeff471d087ecff867fe29232732b3f3d423860b73d6f26ee9b54d75e4ce'
    skip = set((HERE / 'SignerBypass2752.txt').read_text().split())
    records = [line.split('\t') for line in raw.decode().splitlines()]
    scope = {oid: m for role, m, oid, n in records if role != 'extra' and m not in skip}
    assert len(scope) == 2019
    ids = {oid for _, _, oid, _ in records}
    protected = {'SignLogOwnerComplete2752', 'SignCallFloor2752',
                 'SignLogBootComplete2752', 'SignLogCapLocalWitness2752'}
    for ref in ('8b8208eba', '32769899c'):
        table = subprocess.check_output(['git', 'show', ref + ':docs/reduction/StepCensusA52752.md'],
                                        cwd=ROOT).decode()
        for line in table.splitlines():
            if line.startswith('| 7') and '.lean' in line.split('|')[8]:
                protected.add(line.split('|')[8].split()[2][:-5])
    counts, possible = Counter(), {}
    for oid, src in read_blobs(ids):
        lines = src.splitlines(keepends=True)
        for line in lines:
            if not REPORT.fullmatch(line):
                counts.update(WORD.findall(line))
        if oid in scope and scope[oid] not in protected:
            for name, start, body in blocks(lines):
                possible[scope[oid], start, name] = body
    extra = set().union(*(inventory(ref) for ref in ('339386afd', 'a2a21a3d0', '7861ba0a8'))) - ids
    sought = {name for _, _, name in possible}
    for _, src in read_blobs(extra):
        sought.difference_update(WORD.findall(src))
    print('guard', len(ids), len(extra))
    step = gross = dry = 0
    while True:
        picked = [k for k in possible if k[2] in sought and counts[k[2]] == 1]
        if not picked:
            break
        step += 1
        subtotal = 0
        for key in sorted(picked):
            body = possible.pop(key)
            counts.subtract(WORD.findall(body))
            size = len(body.encode())
            compact = len(''.join(body.split()).encode())
            gross += size
            dry += compact
            subtotal += compact
            print('candidate', step, *key, size, compact, sep='\t')
        print('round', step, len(picked), subtotal)
    print('bytes', gross, dry)


if __name__ == '__main__':
    run(Path(sys.argv[1]))
