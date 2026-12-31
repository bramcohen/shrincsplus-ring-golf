"""Measure only proof continuations outside earlier spacing estimates."""
from collections import Counter
import csv
import hashlib
from pathlib import Path
import re
import subprocess
import sys

folder = Path(sys.argv[1])
base = 'cae8a714ff12afbe5e04d2c7ca754b8be88a2c0f'


def rows(name, digest):
    data = (folder/name).read_bytes()
    assert hashlib.sha256(data).hexdigest()==digest
    return list(csv.reader(data.decode().splitlines(), delimiter='\t'))[1:]


sizes = {m:int(n) for m,n,kind in rows('sizes.tsv',
    '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13') if kind=='src'}
for m,_,_,delta in rows('redirects.tsv',
        'b015389242554292d940aec9436f35c6af95b2e8bf09d31a77696f3b0bc5766a'):
    if m in sizes:
        sizes[m] -= int(delta)

family = re.compile(r'^(?:Uniform275[24])?(Ordinary|Outside|Transport|Alias29Contacts|High|Verif|ChainRim)')
blocks = re.compile(r'^/-((?:(?!/-|-/).)*?)-/[ \t]*\n', re.S|re.M)
spaces = re.compile(r'(?<=[\w)\]}]) (:=|:|=|→|∧|≤|≥|≠|↔|∈|\+|\*|∨|<|>|=>) (?=[\w(])')
comma = re.compile(r'(?<=[\w)\]}]), (?=[\w(])')
decl = re.compile(r'^(?:(?:private|protected|noncomputable) )*(?:theorem|lemma|def|example|instance) ')
by = Counter()
byfile = Counter()
digest = hashlib.sha256()


def account(m, group, x):
    x = blocks.sub('\n',x)
    if any(v in x for v in ('/-','-/','"','\t')):
        return
    active = proof = False
    levels = set()
    fixed = set()
    lines = []
    for l in x.splitlines()+['end']:
        if not l.strip():
            continue
        if not l.startswith(' '):
            rank = 0
            ranks = {}
            for v in sorted(levels):
                rank = v if v in fixed else rank+1
                ranks[v] = rank
            for n,s in lines:
                new = ' '*ranks[n]+comma.sub(',',spaces.sub(r'\1',s))
                assert new.replace(' ','')==s.replace(' ','')
                gain = n+len(s)-len(new)
                by[group] += gain
                byfile[m] += gain
                digest.update((m+'\0'+new+'\n').encode())
            active = bool(decl.match(l))
            proof = False
            lines = []
            levels = set()
            fixed = set()
        elif active:
            s = l.lstrip(' ')
            n = len(l)-len(s)
            levels.add(n)
            if not proof:
                fixed.add(n)
            if any(t in l for t in ('--',chr(96),'«','»')):
                active = False
                lines = []
            elif proof:
                lines.append((n,s))
        if active and ':= by' in l and '--' not in l:
            proof = True


tree = subprocess.check_output(['git','ls-tree','-l',base+':src'],text=True)
with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as p:
    for entry in tree.splitlines():
        meta,path = entry.split('\t')
        m = path[:-5]
        hit = family.match(m)
        if not hit or not path.endswith('.lean') or sizes.get(m)!=int(meta.split()[3]):
            continue
        p.stdin.write((meta.split()[2]+'\n').encode())
        p.stdin.flush()
        assert int(p.stdout.readline().split()[2])==sizes[m]
        data = p.stdout.read(sizes[m])
        assert p.stdout.read(1)==b'\n'
        account(m,hit[1],data.decode())
    p.stdin.close()
print(sorted(by.items()))
print(sum(v>0 for v in byfile.values()),sum(by.values()),digest.hexdigest())
for k in (100,250,500):
    print(k,sum(by.values())-sum(v for _,v in byfile.most_common(k)))
