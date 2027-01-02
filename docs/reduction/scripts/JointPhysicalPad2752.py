"""Joint H-pad, restricted sweep and physical late padding at the same receipt."""
import re
import sys
from fractions import Fraction as F
from math import ceil
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from Uniform2754WorkerThreeEarly import weights,T

text=(HERE.parents[2]/"src"/"Uniform2752LargePortTotals.lean").read_text()
rows=[list(map(int,x.split(','))) for x in re.findall(r"\[([0-9, \n]{40,})\]",text)]
assert list(map(sum,rows))==[1199707,4037459,47150]
W=weights()
dp={45:{0:(0,())}}
for m in range(46,74):
    dp[m]={}
    sub=0
    for n in range(m,45,-1):
        if n<=68<m or n<=72<m:
            break
        widths=[k for k in range(3) if m-46<len(rows[k])]
        sub+=sum(W[16<<k,n]/W[16<<k,m]*rows[k][m-46] for k in widths)
        for c,(price,path) in dp[n-1].items():
            cand=(price+ceil(sub),path+(m,))
            t=c+len(widths)
            if t not in dp[m] or cand<dp[m][t]:
                dp[m][t]=cand
# Reuse the Pareto frontier of late schedules without its standalone report.
import contextlib
import io
import runpy
with contextlib.redirect_stdout(io.StringIO()):
    late=runpy.run_path(str(HERE/"LateWholePad2752.py"))
for c in (18,21,24,30):
    price,path=dp[73][c]
    D=609093949-5284316+price
    limit=5584610697-D-33855*T//10
    p,used,cuts=min((x for x in late['front'][28] if x[0]<=limit),key=lambda x:x[1])
    assert D<=644184528 and D+T*(1250+F(4271,2))+p<=5584610697
    print(c,path,price,D,p,sum(late['frame'])-used,cuts,limit-p)

# Alternative with the old low cap and unchanged 4711.5 interface.
fixedlimit=1440*T
p,used,cuts=min((x for x in late['front'][28] if x[0]<=fixedlimit),key=lambda x:x[1])
assert 1136+F(4271,2)+F(p,T)<=F(9423,2)
print('fixed low',p,sum(late['frame'])-used,cuts,fixedlimit-p)
