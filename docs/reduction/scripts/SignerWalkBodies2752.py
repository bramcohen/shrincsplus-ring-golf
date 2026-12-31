"""Estimate proof bodies removable by keeping the event-bearing HT3 proof."""
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
PIN = '7861ba0a8'
names = {}


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT).decode()


paths = git('ls-tree', '-r', '--name-only', PIN, 'src').splitlines()
for f in paths:
    if not f.startswith(('src/SignLogBoot', 'src/SignLogHT3')):
        continue
    src = git('show', PIN + ':' + f)
    for m in re.finditer(r'^theorem (\S+) .*?(?=^\S|\Z)', src, re.M | re.S):
        header, sep, body = m[0].partition(' := by\n')
        if sep:
            names.setdefault(m[1], []).append((f, ' '.join(header.split()), body))


gross = 0
count = 0
for n in sorted(names):
    if not n.endswith('_writes'):
        continue
    k = n[:-7]
    if k not in names or len(names[k]) != 1 or len(names[n]) != 1:
        continue
    f, weak, body = names[k][0]
    stronger, rich, _ = names[n][0]
    if not f.startswith('src/SignLogHT3') or not stronger.startswith('src/SignLogBoot'):
        continue
    plain = rich.replace(n, k, 1).replace('{hash : Hash} ', '', 1)
    plain = re.sub(r'ExtendsWrites hash \w+ \w+ ∧ ', '', plain)
    if plain.replace('LiveSegment', 'FixedSegment') != weak:
        continue
    body = re.sub(r'/-.*?-/|--[^\n]*', '', body, flags=re.S)
    size = sum(len(line.rstrip().encode()) + 1 for line in body.splitlines() if line.strip())
    print(k, size, f, stronger)
    count += 1
    gross += size
print(count, 'proofs', gross, 'gross', gross - 512*count - 4096, 'net')
