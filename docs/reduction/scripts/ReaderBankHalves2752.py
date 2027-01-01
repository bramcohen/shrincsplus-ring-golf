"""Size two materialized halves per guard load with sixteen separate decisions each."""
from hashlib import sha256
from pathlib import Path
from collections import Counter
import sys

raw=Path(sys.argv[1]).read_bytes()
assert sha256(raw).hexdigest()=='430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13'
sizes={m:int(n) for m,n,_ in (s.split('\t') for s in raw.decode().splitlines()[1:])}
stats=Counter()
digest=sha256()
for q in range(9,28):
    stem=f'Uniform2752FinalPProductGBankQ{q}'
    defs=''
    for p in range(2):
        defs+=f'def part{p} : NatBank := eval% NatBank.build (guardFeeLeaf {q}) 11 {p} 2\n'
        start=f'theorem part{p}_ok : part{p} = NatBank.build (guardFeeLeaf {q}) 11 {p} 2 := by\n'
        body=start+4*'  all_goals refine natBank_bit_eq ?_ ?_\n'+f'  all_goals decide +kernel\n#print axioms part{p}_ok\n'
        digest.update(body.encode())
        stats['proofs']+=len(body.encode())
    defs+=f'def gBankQ{q} : NatBank := .bit part0 part1\n'
    digest.update(defs.encode())
    stats['defs']+=len(defs.encode())
    stats['files']+=3
    stats['old']+=sum(sizes[stem+s] for s in ['Defs','A','B'])
    cuts=[(0,2),(1,2)]
    for _ in range(4):
        cuts=[(i+s*b,2*s) for i,s in cuts for b in [0,1]]
    assert sorted(cuts)==[(i,32) for i in range(32)]
    assert sorted(i+32*j for i,_ in cuts for j in range(128))==list(range(4096))
    stats['decisions']+=len(cuts)
    stats['leaves']+=4096
print(stats,digest.hexdigest())
print(stats['old']-stats['proofs']-stats['defs']-stats['files']*900)
