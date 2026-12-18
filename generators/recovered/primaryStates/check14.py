from Uniform2753GridSharing import profiles
from pathlib import Path
from fractions import Fraction
import sys
for fn in sys.argv[1:]:
 for line in Path(fn).read_text().splitlines():
    q,u,j,x,d=map(int,line.split())
    rows=list(profiles(Path(f'/tmp/primaryStates/maxima/prof_{u}_{q}').read_text().splitlines(),j,u,q,2))
    expected=sum(m*max((134/2048)**r*s for r,s in enumerate(p)) for m,p in rows)
    print(q,u,j,expected,x/d,(x/d)/expected)
