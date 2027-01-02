"""List residual terminal theorem candidates. This is a lexical screen only."""
from collections import Counter
from contextlib import redirect_stdout
from hashlib import sha256
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ReaderNames2752 import excluded, sample
from ReaderLoadCut2752 import source
import csv
import subprocess

word = re.compile(r"[\w']+")
theorem = re.compile(r"^(?:private )?(?:noncomputable )?(?:lemma|theorem|def|abbrev) ([A-Za-z][A-Za-z0-9_]{4,})(?=\s|$)")
report = re.compile(r"^#print axioms [\w'.]+\s*$")
public = re.compile(r'security|complete|admission|certificate|images|reader|root|supplier|budget|hkg|proveAll',re.I)
spacing = re.compile(r'(?<=[\w)\]}])( := | : |, )(?=[\w(])')


def blocks(m,lines):
    for j,line in enumerate(lines):
        h = theorem.match(line)
        if not h or public.search(h[1]):
            continue
        if '--base' not in sys.argv and not re.match(r'^(?:private )?(?:lemma|theorem) ',line):
            continue
        if j and lines[j-1].strip().endswith((' in',']','-/')):
            continue
        k = j+1
        while k<len(lines) and (not lines[k].strip() or lines[k].startswith(' ')):
            k+=1
        if k<len(lines) and lines[k].startswith(('|','where','termination','decreasing')):
            continue
        body = ''.join(lines[j:k]).rstrip()
        if ':=' not in body or any(t in body for t in ('/-','-/','--','"')):
            continue
        cost = len(spacing.sub(lambda t:t[0].strip(),body).encode())
        yield h[1],(m,j+1,j+len(body.splitlines()),cost,word.findall(body))


def main():
    n = Counter()
    possible = {}
    extra = {r['module']:int(r['bytes']) for r in csv.DictReader(
        Path(sys.argv[1]).read_text().splitlines(),delimiter='\t') if r['origin'] == 'src'}
    for m,text in sample(sys.argv[1]):
        del extra[m]
        lines = text.splitlines(keepends=True)
        for line in lines:
            if not report.fullmatch(line) and not line.startswith('import '):
                n.update(word.findall(line))
        if excluded(m) or '2752' in m or m.startswith('Match_'):
            continue
        possible.update(blocks(m,lines))
    with redirect_stdout(sys.stderr):
        for _,text in source(extra):
            n.update(word.findall(text))
    if '--base' in sys.argv:
        # Count all bodies outside the identical-source sample on the integration base.
        base = '339386afd172a8757d2d44c12a1465f0d8a734ff'
        def blobs(rev):
            raw = subprocess.check_output(['git','ls-tree','-rl',rev,'src/'])
            return {f.decode()[4:-5]:(oid,int(k)) for line in raw.splitlines()
                    for _,_,oid,k,f in [line.split(maxsplit=4)] if f.endswith(b'.lean')}
        old = blobs('cae8a714ff')
        present = {r['module']:int(r['bytes']) for r in csv.DictReader(
            Path(sys.argv[1]).read_text().splitlines(),delimiter='\t') if r['origin'] == 'src'}
        with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as git:
            for m,(oid,k) in blobs(base).items():
                if old.get(m)==(oid,k) and present.get(m)==k:
                    continue
                git.stdin.write(oid+b'\n')
                git.stdin.flush()
                assert git.stdout.readline().split()==[oid,b'blob',str(k).encode()]
                text = git.stdout.read(k).decode()
                assert git.stdout.read(1)==b'\n'
                for line in text.splitlines():
                    if not line.startswith('import '):
                        n.update(x for x in word.findall(line) if x in possible)
            git.stdin.close()
    digest = sha256()
    total = conservative = 0
    for level in range(1,100):
        batch = sorted(name for name in possible if n[name]==1)
        if not batch:
            break
        savings = 0
        for name in batch:
            m,a,b,size,tokens = possible.pop(name)
            row = f'{level}\t{m}\t{a}-{b}\t{name}\t{size}\n'
            digest.update(row.encode())
            conservative += size - sum(max(0,len(x)-3) for x in tokens if x.isascii() and not x.isdecimal())
            n.subtract(tokens)
            savings += size
            if '--rows' in sys.argv:
                print(row,end='')
        total += savings
        print(level,len(batch),savings,total,conservative,file=sys.stderr)
    print(digest.hexdigest(),file=sys.stderr)


if __name__=='__main__':
    main()
