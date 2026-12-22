"""Build verified moments in batches small enough for the kernel."""
from pathlib import Path
from math import prod
import sys
from patterns import S
from W5RankTables import targets


def key(m):
    k = 1
    for v in m:
        k = k*16 + v
    return k


def branch(entries, leaf):
    if len(entries) == 1:
        return leaf(entries[0])
    j = len(entries)//2
    return f'(.fork {key(entries[j][0])} {branch(entries[:j],leaf)} {branch(entries[j:],leaf)})'


def compute(rows, m):
    return sum(f*prod((p>>(16*i))%65536 for i in m) for f,z,p in rows)


def render(b, rows, size):
    keys = {tuple(sorted(y for x in m if (y:=x&d))) for _,_,m,_ in S for d in range(16)}
    keys = sorted(keys,key=key)
    assert len(set(map(key,keys))) == len(keys) == 782
    s = f"""import Uniform2754LateWeightedCache
import Uniform2754LateWeightedTable{b}

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Rank

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
"""
    entries = [(m,compute(rows,m)) for m in keys]
    parts = []
    for j,i in enumerate(range(0,len(entries),size)):
        name = f'mom{b}_{j}'
        parts.append((keys[i],name))
        tree = branch(entries[i:i+size],lambda row:f'(.leaf {list(row[0])} {row[1]})\n')
        s += f"""
def {name} : Tree :=
  {tree.strip()}

theorem {name}_ok : {name}.check (testMoment table{b}) = true := by decide +kernel
"""
    tree = branch(parts,lambda row:row[1])
    def proof(parts):
        if len(parts)==1:
            return parts[0][1]+'_ok'
        j=len(parts)//2
        return f'(Bool.and_eq_true _ _ |>.mpr ⟨{proof(parts[:j])},{proof(parts[j:])}⟩)'
    return s+f"""
def moments{b} : Tree := {tree}

theorem moments{b}_ok : moments{b}.check (testMoment table{b}) = true :=
  {proof(parts)}

#print axioms moments{b}_ok
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

"""


if __name__ == '__main__':
    for b,name,n in [(0,'top',255),(1,'second',255),(2,'middle',1445),(8,'last',2025)]:
        rows = targets(name,n)
        size = 12000//len(rows)
        Path(sys.argv[1],f'Uniform2754LateWeightedMoments{b}.lean').write_text('\n'.join(line.rstrip() for line in render(b,rows,size).rstrip().splitlines())+'\n')
