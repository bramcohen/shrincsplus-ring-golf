"""Compare RT-14b bank words with the historical GMP polynomial producer."""
from itertools import product
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0,str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeLateRates as R
from late_direct_short_bank import keep
from late_direct_rate_layout import compact, layout
from LateLeastFrame2752 import PIN, fields

OLD='1a72f82bd73ed78793bd58ca454b82a85abbea00'
def alphabet():
    old=subprocess.check_output(['git','show',OLD+':src/Alias29Alphabet.lean']).decode()
    new=subprocess.check_output(['git','show',PIN+':src/AlphabetRuns2752.lean']).decode()
    for name in ['top','second','middle','last']:
        c,s,m=re.search(r'def '+name+r' : Nat := .*?keys (\d+) (\d+)\) (0x[0-9a-f]+)',new).groups()
        c,s,m=int(c),int(s),int(m,16)
        keys=[i+16*j+256*k+4096*(s-i-j-k) for i,j,k in product(range(c+1),repeat=3)
              if i+j+k<=s<=i+j+k+c]
        entries=[key for t,key in enumerate(keys) for _ in range(m>>(3*t)&7)]
        packed=sum(x<<(16*t) for t,x in enumerate(entries))
        expected=int(re.search(r'def '+name+r' : Nat := (0x[0-9a-f]+)',old)[1],16)
        assert packed==expected,name
        print(name,len(entries))
    return old


def regenerate():
    with tempfile.TemporaryDirectory() as td:
        src = Path(td)/'src'
        src.mkdir()
        dest = Path(td)/'generators'/'late_product'
        dest.mkdir(parents=True)
        for name in ('rates.py','rategen.cpp'):
            shutil.copy(R.GEN/name,dest/name)
        (src/'Alias29Alphabet.lean').write_text(alphabet())
        R.GEN = dest
        R.SRC = R.T.G.fold.SRC = src
        return compact(keep(R.generate(trace=True,verify=True)))


if __name__=='__main__':
    bank = regenerate()
    text = subprocess.check_output(['git','show',PIN+':src/LateDirectTables.lean']).decode()
    for flag,part in enumerate(text.split('heads j :=')[1:]):
        head,body = part.split('body j :=')
        h,d = [],[]
        layout(bank,bool(flag),capture=(h,d))
        assert fields(head,len(h),28)==h
        assert fields(body,len(d),21)==d
        print('exact',flag,len(h),len(d))
