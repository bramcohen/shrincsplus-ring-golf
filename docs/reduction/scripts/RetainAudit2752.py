"""Cross-check the rank and menu inputs for RetainDelta2752.

Run with the menus file from RetainInputs2752.py as the only argument.
The catalogue generator reads Alias29Alphabet.lean relative to src.
"""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import os
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SRC = ROOT / "src"
sys.path[:0] = [str(HERE), str(ROOT / "generators")]
import RetainLanes2752 as replay
import Uniform2754ChainRimHistGen as catalogue
from Uniform2754WorkerThreeSixInputs import weight
from warm_menu_fields_2752 import check as check_fields
from warm_policy_2752 import decode, guide


def ranks():
    cases = [(0,16,0), (1,16,1), (2,32,1), (3,64,1), (4,16,7), (5,16,8)]
    count = 0
    cwd = Path.cwd()
    try:
        os.chdir(SRC)
        for a,u,b in cases:
            for n in ((1,) if b==8 else (0,2)):
                if b==8:
                    hist,X = replay.last.hist(),replay.last.X
                else:
                    hist,X = replay.panels(a,n//2)[1],replay.rank.X
                for m in range(16):
                    raw = Counter(tuple(map(int,w)) for w in catalogue.lanes(u,b,n,m))
                    check = {tuple(v for power in z for v in (power%X,power//X)):w
                             for z,w in hist[m].items()}
                    assert raw==check, (u,b,n,m)
                    count += 1
    finally:
        os.chdir(cwd)
    assert count==176
    print("catalogue histograms",count)


def start(q,slot,far,k):
    width = 256 if far else 512
    return max(0,width-guide.window(q,7-slot,width)-2*q-k*((2<<slot)-2))


def menus(lines):
    a,b = (SRC/"WarmPolicyData2752.lean").read_text().split("def data : Array Nat")
    planes = [int(x,16) for x in re.findall(r"0x[0-9a-f]+",a)]
    words = [decode(int(x,16)) for x in re.findall(r"expand (0x[0-9a-f]+)",b)]
    assert (len(planes),len(words))==(312,747)
    count = fields = roots = 0
    for q in range(3,29):
        load,*weights = next(lines).split()
        assert int(load)==q and len(weights)==3
        for u,val in zip((16,32,64),weights):
            assert abs(Fraction(float(val))-weight(u,q)) <= weight(u,q)/2**53
        for s in range(12):
            if s==4:
                continue
            for far in range(1+(s<4)):
                *caps,n = map(int,next(lines).split())
                assert len(caps)==q+1
                for k,v in enumerate(caps):
                    if s<4:
                        assert v==start(q,s,far,k)
                    else:
                        assert v==guide.invoice(q,25+s,q if s<8 else k)
                    assert 0<=v<=512
                    roots += 1
                fees = []
                for _ in range(n):
                    *values,ops = next(lines).split()
                    v,x,y,z,t = map(int,values)
                    j = (v+(4 if s>=10 else 2)).bit_length()-1
                    word = words[(planes[12*(q-3)+s]>>(10*j))&1023]
                    assert len(ops)==512 and set(ops)<=set('012')
                    assert word==sum(int(i)<<(2*k) for k,i in enumerate(ops))
                    fees.append((v,x,y,z,t,word))
                    count += len(ops)
                check_fields(s,far,fees[::-1])
                fields += len(fees)
    assert next(lines,None) is None
    assert count==1464320
    print("roots",roots,"fee tuples",fields,"actions",count)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    ranks()
    with Path(sys.argv[1]).open() as f:
        menus(f)
