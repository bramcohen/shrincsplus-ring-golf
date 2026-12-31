"""Size proof-carrying binary nodes for the completed Trim route."""
from hashlib import sha256
from collections import Counter
import subprocess,re

pin='c62a59a2c601966b1edf6add5b43aab7539e0e99'
def git(*args):
    return subprocess.check_output(['git',*args]).decode()

def main():
    assert __debug__
    names=git('ls-tree','--name-only',pin+':src').splitlines()
    counts=Counter()
    by_name={}
    roots=[]
    for name in names:
        m=re.fullmatch(r'Uniform2754RimArithmeticFusion(?:Early|Late)34TrimTree(\d+)At(\d+)N(\d+)Closed2752.lean',name)
        if not m:continue
        code,start,size=map(int,m.groups())
        src=git('show',f'{pin}:src/{name}')
        first=src.index('def support :=')
        root='theorem ready' in src
        end=src.index('theorem ready' if root else '#print axioms certified')
        nodes=src.split('def support := ')[1].splitlines()[0].split(' ++ ')
        assert len(nodes)>=2
        kids=[a.removesuffix('.support') for a in nodes]
        assert ' + '.join(k+'.answer c h' for k in kids) in src
        assert re.findall(r'(Trim\w+)\.certified',src[first:end])==kids
        assert src[first:end].count('Direct.append')==len(kids)-1
        pos=start
        for k in kids:
            tag,a,b=map(int,re.fullmatch(r'Trim(?:Block|Tree)(\d+)At(\d+)N(\d+)',k).groups())
            assert tag==code and a==pos
            pos+=b
        assert pos==start+size
        by_name['TrimTree%dAt%dN%d'%(code,start,size)]=(src,kids)
        if root:roots.append('TrimTree%dAt%dN%d'%(code,start,size))
        counts['old']+=len(src[first:end].encode())
        counts['full']+=len(src.encode())
        counts['root']+=root
        counts['files']+=1
        counts['kids']+=len(kids)
    compact=sha256()
    total=0
    used=set()
    for root in roots:
        src,kids=by_name[root]
        text=src[src.index('namespace '):src.index('def support :=')]
        terms=[]
        def reduce(k):
            if k.startswith('TrimBlock'):
                return '(box '+k+'.certified)'
            assert k not in used
            used.add(k)
            xs=by_name[k][1]
            q=reduce(xs[0])
            for x in xs[1:]:q='(cat '+q+' '+reduce(x)+')'
            if k==root:return q
            name='t'+str(len(terms))
            terms.append(f'private def {name} := {q}\n')
            return name
        q=reduce(root)
        text+=''.join(terms)
        text+='def p := '+q+'\ndef support := p.jobs\ndef answer := p.val\n'
        text+=src[src.index('theorem certified'):].split(':=')[0]+':= p.ok\n'
        text+=src[src.index('theorem ready'):]
        compact.update(text.encode())
        total+=len(text.encode())
    assert len(used)==70 and len(roots)==9
    print('compact',total,compact.hexdigest())
    print(counts)
if __name__=='__main__':
    main()
