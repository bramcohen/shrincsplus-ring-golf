"""Replay the scalar selector using one shrinking list per row."""
from collections import Counter
from hashlib import sha256
from math import comb
from pathlib import Path
import subprocess
import sys
sys.path.insert(0,str(Path.cwd()))
from generators.CandidateProduct import block
from generators import CandidateProductRows as rows

# Survivor and valT parsers from RadiusRebuild2752 at ca401d022.
def survivor(sh):
    counts = Counter()
    for coeff, full, windows in rows.corners(sh):
        counts[rows.profile(rows.SHAPES[sh][2], full, windows, 0, rows.RATES[0])] += coeff
    return rows.survivors(counts, sh)


def evaluate(text, q):
    """Read the balanced natural comparison syntax, including both defaults."""
    tokens = iter(text.split(':=', 1)[1].split())

    def term():
        op = next(tokens)
        if op != 'if':
            value = int(op, 0)
            return lambda b, k: value
        assert next(tokens) == 'natLeBool'
        left = next(tokens)
        if left.startswith('('):
            assert left in ('(b', "(k'") and next(tokens) == '+' and next(tokens) == '1)'
            limit = int(next(tokens))
            def test(b, k):
                return (b if left == '(b' else k) + 1 <= limit
        else:
            variable = next(tokens)
            assert variable in ('b', "k'")
            def test(b, k):
                return int(left) <= (b if variable == 'b' else k)
        assert next(tokens) == 'then'
        yes = term()
        assert next(tokens) == 'else'
        no = term()
        return lambda b, k: (yes if test(b, k) else no)(b, k)

    table = term()
    assert next(tokens, None) is None
    return [table(b, k) for b in range(12) for k in range(q+1)]


def audit():
    tables={s:survivor(s) for s in (0,1,2,4,5)}
    digest=sha256()
    counts=Counter()
    for u,loads in [(16,range(9,28)),(32,range(12,26))]:
        for q in loads:
            tag=f'{q}_{u}'
            suffix='Table' if q>=22 else ''
            src=subprocess.check_output(['git','show',
                f'6263f64d0:src/ProductScalar{tag}Cuts2752{suffix}.lean'],text=True)
            tree=src.split('def valT_'+tag,1)[1].split('theorem',1)[0]
            vals=evaluate(tree,q)
            counts['cells']+=1
            for b in range(11 if u==16 else 5):
                sh,rate=block(b,u)
                p,d=rate.numerator,rate.denominator
                if not b:
                    d=u-1
                r=rows.SHAPES[sh][1]
                for k in range(q+1):
                    N=q-k
                    F=[]
                    for m in range(N+1):
                        cs=tables[sh].get((k,m),[])
                        assert cs or not sh and m
                        F.append((32768*r)**(N-m)*sum(
                            a*12321**(k+m-i)*10000**(q-k-m+i)*vals[(b+1)*(q+1)+i]
                            for i,a in enumerate(cs)))
                    Y=r*(16*r)**k*(32768*r)**N*10000**q
                    limit=vals[b*(q+1)+k]*(111*d)**N*Y
                    counts['rows']+=1
                    Z=F
                    for w in reversed(range(N+1)):
                        l=N-w
                        scale=(100*d)**w*111**l
                        old=scale*sum(comb(w,i)*4**i*comb(l,j)*p**j*d**(l-j)*F[i+j]
                                      for i in range(w+1) for j in range(l+1))
                        assert len(Z)==w+1
                        new=scale*sum(comb(w,i)*4**i*z for i,z in enumerate(Z))
                        assert old==new and 0<=new<=limit,(tag,b,k,w)
                        digest.update(f'{tag} {b} {k} {w} {new:x}\n'.encode())
                        counts.update(bills=1,old=(w+1)*(l+1),dots=w+1,steps=w)
                        counts['width']=max(counts['width'],new.bit_length())
                        Z=[d*x+p*y for x,y in zip(Z,Z[1:])]
    print(counts,digest.hexdigest())

if __name__=='__main__':
    audit()
