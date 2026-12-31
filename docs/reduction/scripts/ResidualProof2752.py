"""Screen isolated theorem bodies in the frozen S projection. No builds."""
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

revs = ('cae8a714ff','6263f64d0','315d20a4c','339386afd','11712f7af','a2a21a3d0')
omit = re.compile('FinalP|Product|RimArithmetic|Ordinary|PairedLow|Outside|Transport|ChainRadius|'
                  'Alias29Contacts|High|Verif|Load|Alias29Check|ChainRim|Alias29Eval|Alias29Cached|'
                  'Interior|Salt|ShrinkTrim|Image|Nonce|Sign|Reader|Security|Keygen|'
                  'Uniform2754(Final|.*Ledger|Remaining|Limited|ChainBins|Replay|Certified)')
ident = re.compile(r"[A-Za-z_][A-Za-z_0-9']{4,}")
decl = re.compile(r"^theorem ([A-Za-z_][A-Za-z_0-9']{4,})(?=\s|:).*?(?=^\S|\Z)",re.S|re.M)


def tree(ref):
    data = subprocess.check_output(['git','ls-tree','-l',ref+':src'],text=True)
    for line in data.splitlines():
        meta,p = line.split('\t')
        if p.endswith('.lean'):
            yield p[:-5],int(meta.split()[3]),meta.split()[2]


def sources():
    seen = set()
    with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as p:
        for ref in revs:
            for m,n,o in tree(ref):
                if (m,o) in seen:
                    continue
                seen.add((m,o))
                p.stdin.write((o+'\n').encode())
                p.stdin.flush()
                assert int(p.stdout.readline().split()[2]) == n
                t = p.stdout.read(n).decode()
                assert p.stdout.read(1) == b'\n'
                yield m,n,o,t


def main(base):
    assert __debug__
    raw = (base/'sizes.tsv').read_bytes()
    assert sha256(raw).hexdigest() == '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13'
    sizes = {r['module']:int(r['bytes']) for r in csv.DictReader(raw.decode().splitlines(),delimiter='\t')
             if r['origin']=='src'}
    delta = (base/'redirects.tsv').read_bytes()
    assert sha256(delta).hexdigest() == 'b015389242554292d940aec9436f35c6af95b2e8bf09d31a77696f3b0bc5766a'
    for row in delta.decode().splitlines()[1:]:
        m,_,_,d = row.split('\t')
        if m in sizes:
            sizes[m] -= int(d)
    counts = Counter()
    candidates = {}
    taken = set()
    for m,n,o,t in sources():
        # Limit comment removal to single-level column-zero blocks and full lines.
        t = re.sub(r'^/-(?:(?!/-|-/).)*?-/[ \t]*$', '', t, flags=re.S|re.M)
        t = re.sub(r"^(?:[ \t]*--[^\n]*|#print axioms [\w.']+[ \t]*)$", '', t, flags=re.M)
        counts.update(ident.findall(t))
        if m in taken or sizes.get(m)!=n or omit.search(m) or '/-' in t or '-/' in t:
            continue
        taken.add(m)
        for z in decl.finditer(t):
            name = z[1]
            previous = t[:z.start()].rstrip().split('\n')[-1]
            if re.match(r'(@|include|omit|.*\bin$)',previous) or 'security' in name.lower():
                continue
            header, sep, body = z[0].partition(':= by')
            if not sep or ':=' in header or '--' in body or 'where' in body or '@[' in body:
                continue
            # Only charge post-by non-whitespace bytes.
            size = len(''.join(body.split()).encode())
            if size >= 64:
                candidates[name] = (m,o,size,body)
    digest = sha256()
    total = 0
    for layer in range(len(candidates)+1):
        dead = sorted(k for k in candidates if counts[k]==1)
        if not dead:
            break
        removed = 0
        for k in dead:
            m,o,n,body = candidates.pop(k)
            counts.subtract(ident.findall(body))
            removed += n
            line = f'{layer} {m} {o} {k} {n}'
            digest.update((line+'\n').encode())
            if '--list' in sys.argv:
                print(line)
        total += removed
        print('pass',layer,len(dead),removed)
    print('eligible files',len(taken),'bytes',total,digest.hexdigest())


if __name__=='__main__':
    main(Path(sys.argv[1]))
