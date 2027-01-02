"""Measure balanced tree and size statements in the Alias29Check family."""
from collections import Counter,defaultdict
from hashlib import sha256
from pathlib import Path
import re
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from ReaderNames2752 import sample

tree = re.compile(r'theorem (([qw]\d+)([LR]*)) : Tree.test (\w+) (\w+)((?:\.(?:left|right))*) = true := (.*)')
size = re.compile(r'shapeSafe (\d+) (\d+) \(phase (\d+) \1 (\d+)\) ∧ singleSafe \1 \(uniform \3 \1 \4\)')
count = Counter()
digest = sha256()
for m,s in sample(sys.argv[1]):
    if not re.fullmatch(r'Alias29Check\d\d[A-Z]',m):
        continue
    groups = defaultdict(dict)
    for i,line in enumerate(s.splitlines(),1):
        if match:=tree.fullmatch(line):
            name,key,path,f,t,suffix,rhs = match.groups()
            assert suffix == ''.join('.left' if ch=='L' else '.right' for ch in path)
            assert rhs in ('by decide +kernel',f'Tree.join _ {t}{suffix} {name}L {name}R')
            assert path not in groups[key]
            groups[key][path] = i,line,f,t,rhs
        elif line.startswith('theorem size'):
            compact,n = size.subn(r'Sz \1 \2 \3 \4',line)
            count.update(sizeBytes=len(line.encode())-len(compact.encode()),sizeHits=n)
    for key,nodes in groups.items():
        if len(nodes)==1:
            continue
        i,root,f,t,_ = nodes['']
        depths = {len(p) for p,(_,_,_,_,rhs) in nodes.items() if rhs=='by decide +kernel'}
        assert len(depths)==1
        depth = depths.pop()
        assert len(nodes)==2**(depth+1)-1
        for path,(j,line,g,v,rhs) in nodes.items():
            assert (f,t)==(g,v)
            assert (len(path)==depth)==(rhs=='by decide +kernel')
            assert len(path)<=depth and i-len(nodes)<j<=i
        new = (root.split(':=')[0]+':= by\n'
               f'  iterate {depth} all_goals apply Tree.join\n'
               '  all_goals decide +kernel\n'
               f'#print axioms {key}\n')
        old = sum(len(line.encode())+1 for _,line,*_ in nodes.values())
        diff = old-len(new.encode())
        count.update(trees=1,old=old,saved=diff,leaves=2**depth)
        count[depth]+=1
        row = f'{m}\t{i-len(nodes)+1}-{i}\t{key}\t{depth}\t{diff}\n'
        digest.update(row.encode())
        if '--rows' in sys.argv:
            print(row,end='')
print(dict(count),digest.hexdigest(),file=sys.stderr)
