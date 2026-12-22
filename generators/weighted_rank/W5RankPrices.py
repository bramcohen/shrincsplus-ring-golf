"""Compute and batch the inclusion-exclusion checks for each bank."""
from pathlib import Path
from functools import reduce
from operator import or_
import sys
from W5RankMoments import targets, compute, S, key, branch


def prices(b, count, rows):
    masks = {tuple(sorted(y for x in m if (y:=x&d))) for _,_,m,_ in S for d in range(16)}
    cache = {m:compute(rows,m) for m in masks}
    def value(m,fail):
        need = reduce(or_,m,0) & ~fail
        num = 0
        for d in range(16):
            if (need&d)==d:
                xs = tuple(sorted(y for x in m if (y:=x&(d|fail))))
                num += (-1)**d.bit_count() * cache[xs] * count**(len(m)-len(xs))
        den = count**(len(m)+1)
        assert 0 <= num <= den
        return ((num<<48)+den-1)//den
    s = f"""import Uniform2754LateWeightedQuick
import Uniform2754LateWeightedMoments{b}

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Rank

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
"""
    for t,stop in [(1,True),(2,True),(3,True),(4,True),(4,False)]:
        phase = t-1 if stop else 4
        date = 4*b+t-1
        keys = sorted({m for step,last,m,_ in S if step==t and last==stop},key=key)
        entries = [(m,value(m,1<<(t-1) if stop else 0)) for m in keys]
        test = f'testPrice moments{b} {date} {str(stop).lower()}'
        parts=[]
        for i in range(0,len(entries),64):
            name = f'cost{b}_{phase}_{i//64}'
            parts.append((keys[i], name))
            tree = branch(entries[i:i+64],lambda row:f'(.leaf {list(row[0])} {row[1]})\n')
            s += f"""
def {name} : Tree :=
  {tree.strip()}

theorem {name}_ok : {name}.check ({test}) = true := by decide +kernel
"""
        def proof(xs):
            if len(xs)==1:
                return xs[0][1]+'_ok'
            i=len(xs)//2
            return f'(Bool.and_eq_true _ _ |>.mpr ⟨{proof(xs[:i])},{proof(xs[i:])}⟩)'
        s += f"""
def costs{b}_{phase} : Tree := {branch(parts,lambda row:row[1])}

theorem costs{b}_{phase}_ok : costs{b}_{phase}.check ({test}) = true :=
  {proof(parts)}
"""
    s += """
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted"""
    return '\n'.join(line.rstrip() for line in s.splitlines())+'\n'


if __name__ == '__main__':
    for b,name,n in [(0,'top',255),(1,'second',255),(2,'middle',1445),(8,'last',2025)]:
        Path(sys.argv[1],f'Uniform2754LateWeightedCosts{b}.lean').write_text(prices(b,n,targets(name,n)))
