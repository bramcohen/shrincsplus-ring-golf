"""Recover every Trim comparison index and size the nine-cut replacement."""
from collections import Counter
from hashlib import sha256
import subprocess
import re

pin='c62a59a2c601966b1edf6add5b43aab7539e0e99'
def git(*args):
    return subprocess.check_output(['git',*args]).decode()

def main():
    assert __debug__
    names=git('ls-tree','--name-only',pin+':src').splitlines()
    total=Counter()
    digest=sha256()
    for code in (500,501,502,503,511,512,513,523,900):
        prefix=f'ShrinkTrimB{code}'
        panel=git('show',f'{pin}:src/{prefix}Panel2752.lean')
        lhs,n,r=re.search(r'theorem verified : Direct.panel (.*) (\d+) \(List.range (\d+)\) = true',panel).groups()
        n,r=int(n),int(r)
        assert 0<=n<=34 and r==(6 if code==900 else 35)
        counts=Counter()
        seen=[]
        for start in range(0,r,4):
            file=f'{prefix}At{start}Slice2752.lean'
            assert file in names
            text=git('show',f'{pin}:src/{file}')
            first=text.index('set_option profiler true in') if 'set_option profiler true in' in text else text.index('theorem r')
            last=text.rindex('#print axioms')
            last=text.index('\n',last)+1
            counts['input']+=len(text[first:last].replace('set_option profiler true in\n','').encode())
            counts['files']+=1
            entries=re.findall(r'^theorem r(\d+)h(\d+) : Direct.cells (.*) (\d+) \[([^\]]+)\] = true',text,re.M)
            expected=[]
            out=''
            for c in range(start,min(r,start+4)):
                m=max(0,n+1-c)
                assert f'theorem r{c} : Direct.row {lhs} {c} {m} = true' in text
                proofs=[]
                for j in range(9):
                    a=4*j
                    if a>=m:
                        proofs.append('rfl')
                        continue
                    items=list(range(a,min(m,a+4)))
                    expected.append((str(c),str(a),lhs,str(c),', '.join(map(str,items))))
                    proofs.append('(by decide +kernel)')
                    seen.extend((c,h) for h in items)
                out+=f'theorem r{c} : V{code} {c} := J{code} {c} '+ ' '.join(proofs)+f'\n#print axioms r{c}\n'
                counts['rows']+=1
            assert entries==expected and len(entries)==text.count('decide +kernel')
            counts['checks']+=len(entries)
            counts['out']+=len(out.encode())
            digest.update(out.encode())
        assert seen==[(c,h) for c in range(r) for h in range(n+1-c)]
        counts['points']=len(seen)
        print(code,n,r,counts)
        total.update(counts)
    print(total)
    print('net',min(281667,total['input'])-total['out']-9*720-10000)
    print(digest.hexdigest())

if __name__=='__main__':
    main()
