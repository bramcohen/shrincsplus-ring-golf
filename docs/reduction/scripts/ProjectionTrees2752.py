"""Count complete checks in the S Alias and Load families, keeping all leaf predicates."""
from collections import Counter,defaultdict
import csv
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys


def main(path):
    assert __debug__
    raw = Path(path).read_bytes()
    assert sha256(raw).hexdigest() == '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13'
    count = defaultdict(Counter)
    digest = sha256()
    for row in csv.DictReader(raw.decode().splitlines(),delimiter='\t'):
        m = row['module']
        if not re.match(r'Alias29Check\d\d[A-I]$|Uniform2754Load(1[5-9]|2[01])Stage',m):
            continue
        f = 'Alias' if m.startswith('Alias29') else 'Load'
        text = subprocess.check_output(['git','show','cae8a714ff:src/'+m+'.lean'])
        assert len(text)==int(row['bytes']),m
        groups = defaultdict(dict)
        for line in text.decode().splitlines(True):
            z = re.match(r'^theorem q(\d+)([LR]*) : Tree.test ',line)
            if not z:
                assert not re.search(r"\bq[0-9]+[LR]+\b",line), (m,line)
                continue
            k,s = z.groups()
            assert s not in groups[k],m
            target = 't'+k+''.join('.left' if c=='L' else '.right' for c in s)
            h = f'theorem q{k}{s} : Tree.test a{k} {target} = true := '
            assert line.startswith(h)
            leaf = line == h+'by decide +kernel\n'
            if not leaf:
                assert line==h+f'Tree.join _ {target} q{k}{s}L q{k}{s}R\n'
            groups[k][s] = (h,leaf,line)
        for k,g in groups.items():
            leaves = [s for s in g if g[s][1]]
            if len(leaves)<2:
                continue
            prefix = min(g,key=len)
            depth = max(map(len,g))-len(prefix)
            assert len(g)==2**(depth+1)-1 and len(leaves)==2**depth
            assert all(s.startswith(prefix) and leaf==(len(s)==len(prefix)+depth)
                       for s,(_,leaf,_) in g.items())
            count[f].update(trees=1,nodes=len(g),leaves=len(leaves),depthmax=0)
            count[f]['depthmax']=max(count[f]['depthmax'],depth)
            for s,(h,leaf,line) in g.items():
                count[f]['original']+=len(line)
                for cap in (2,3,4,5,6,7):
                    height = depth-(len(s)-len(prefix))
                    if height>cap:
                        cost = len(line)
                    elif height==min(cap,depth):
                        cost = len(h)+len('by\n  '+'apply Tree.join <;> '*height+'decide +kernel\n')
                    else:
                        cost = 0
                    count[f][cap]+=len(line)-cost
                digest.update(f'{m} {line}'.encode())
    for family,c in count.items():
        print(family,dict(c))
    print(digest.hexdigest())


if __name__=='__main__':
    main(sys.argv[1])
