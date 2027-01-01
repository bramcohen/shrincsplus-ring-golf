"""Estimate declaration-name changes. Print candidate mapping with --rows. No source edits."""
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys


def sample(path):
    raw = Path(path).read_bytes()
    assert sha256(raw).hexdigest() == '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13'
    sizes = {r['module']:int(r['bytes']) for r in csv.DictReader(raw.decode().splitlines(),delimiter='\t')
             if r['origin'] == 'src'}
    tree = subprocess.check_output(['git','ls-tree','-rl','cae8a714ff','src/'])
    with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as git:
        for entry in tree.splitlines():
            _,_,oid,n,f = entry.split(maxsplit=4)
            m = f.decode()[4:-5]
            if sizes.get(m) != int(n):
                continue
            git.stdin.write(oid+b'\n')
            git.stdin.flush()
            assert git.stdout.readline().split() == [oid,b'blob',n]
            text = git.stdout.read(int(n)).decode()
            assert git.stdout.read(1) == b'\n'
            yield m, text
        git.stdin.close()


def excluded(m):
    short = re.sub('^Uniform275[24]','',m)
    return (re.match('FinalP|ProductScalar|RimArithmetic|Ordinary|PairedLow|Outside|Transport|'
                     'ChainRadius|Alias29Contacts|High|Verif|Load|Alias29Check|ChainRim|'
                     'Alias29Eval|Alias29Cached|Image',short)
            or re.search('Salt|Alias29Blocks|Alias29Sections|Image|Interior|Product|Early34|'
                         'Exact78|Fresh28|Nonce|Reader|Sign|ShrinkTrim',m)
            or re.match('Uniform2754(Final|.*Ledger|Remaining|Limited|ChainBins|Replay|Certified)',m))


def code(text):
    depth = 0
    for line in text.splitlines():
        if depth or '/-' in line:
            depth += line.count('/-') - line.count('-/')
            if depth < 0:
                return
            continue
        if '"' in line or line.startswith(('import ','namespace ','open ','end ','set_option ')):
            continue
        yield line.partition('--')[0]


def main():
    known = set()
    decl = Counter()
    prints = Counter()
    tokens = Counter()
    all_defs = Counter()
    head = re.compile(r"^(?:(?:private|protected|noncomputable) )*(?:theorem|lemma|def|abbrev) (?:[\w']+\.)*([A-Za-z][A-Za-z0-9_]{7,})(?=\s|$)")
    report = re.compile(r"^#print axioms (?:[\w']+\.)*([A-Za-z][A-Za-z0-9_]{7,})\s*$")
    names = re.compile(r"[\w']+")
    files = 0
    for m,text in sample(sys.argv[1]):
        known.update(names.findall(text))
        live = not excluded(m)
        files += live
        local = Counter()
        checked = Counter()
        for line in code(text):
            h = head.match(line)
            if h:
                all_defs[h[1]] += 1
            if live:
                if h:
                    local[h[1]] += 1
                if p := report.match(line):
                    checked[p[1]] += 1
                tokens.update(names.findall(line))
        decl.update(local)
        prints.update(local & checked)
    digits = '0123456789abcdefghijklmnopqrstuvwxyz'
    c = Counter()
    totals = Counter()
    digest = sha256()
    for old in sorted(decl):
        if all_defs[old] != 1:
            continue
        prefix = old[:2] + 'Z'
        while c[prefix] < 36**2:
            a,b = divmod(c[prefix],36)
            c[prefix] += 1
            new = prefix+digits[a]+digits[b]
            if new not in known:
                break
        else:
            raise ValueError(prefix)
        known.add(new)
        unit = len(old)-len(new)
        refs = tokens[old]-1-prints[old]
        assert refs >= 0
        totals.update(names=1,heads=unit,reports=unit*prints[old],refs=refs*unit,capped=min(2,refs)*unit)
        row = f'{old}\t{new}\t{prints[old]}\t{refs}\n'
        digest.update(row.encode())
        if '--rows' in sys.argv:
            print(row,end='')
    print(files,dict(totals),digest.hexdigest(),file=sys.stderr)


if __name__ == '__main__':
    main()
