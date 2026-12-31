"""Emit one small closed integer test, or count direct products."""
from collections import Counter
import sys


def probe(n,w,j=9):
    m = 2**(w*j)*(2**w-1)
    f = m//3 + 137
    y = f
    for i in range(n,0,-1):
        y = y*(f+i)%m
    print(f"""set_option maxRecDepth 14000
set_option maxHeartbeats 5000000
def modulus : Nat := (2^{w})^{j} * (2^{w}-1)
def factor : Nat := modulus / 3 + 137
def folded : Nat → Nat → Nat
  | 0, x => x
  | i+1, x => folded i ((x*(factor+(i+1))) % modulus)
set_option profiler true in
theorem folded_cost : folded {n} factor = {y:#x} := by decide +kernel
#print axioms folded_cost""")


if len(sys.argv) == 3:
    probe(int(sys.argv[1]),int(sys.argv[2]))
    sys.exit(0)

tot=Counter()
for q in range(3,29):
    for k in range(q+1):
        for j in range(k+1):
            a=k-j
            for b in range(min(q-k,25)+1):
                h=j+b
                fine=k<5 and h<6
                for w in range(q-k-b+1):
                    n=q-k-b-w
                    # aggregate D_v*R_{v,w,s} for fine, else D+*R_{+,w,s}
                    tot['rear']+=(a+1)*(16 if fine else 1)
                    # apply s scale for each aggregated vector
                    tot['s']+=a+1
                    # partition d+r≤12 and w+s≤12. early and late share high if d>12.
                    for d in range(n+1):
                        z=int(w<=12)+int(w<=12 and d<=12 and d+w>12)+int(w+a>12)
                        t='fine' if fine else 'coarse'
                        tot[t+'Outer']+=z
                        if fine: tot['fineInner']+=z*15
                        else: tot['coarseInner']+=z
                        if w==0 and not fine: tot['empty']+=1
print(tot, sum(tot.values()))
