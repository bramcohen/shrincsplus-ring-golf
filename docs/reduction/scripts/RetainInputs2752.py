"""Input rows for the same-state price difference, degree 28."""
from pathlib import Path
import sys
import json
from math import factorial
sys.path.insert(0,str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeMenuGuide as guide
import Uniform2754WorkerThreeMoments as mm
from Uniform2754WorkerThreeSixInputs import weight


def menus(q):
    print(q, *(float(weight(u,q)) for u in (16,32,64)))
    for slot in range(12):
        if slot == 4:
            continue
        for far in range(1+(slot < 4)):
            if slot < 4:
                w = 256 if far else 512
                caps = [max(0,w-guide.window(q,7-slot,w)-2*q-k*((2 << slot)-2))
                        for k in range(q+1)]
            elif slot < 8:
                caps = [guide.invoice(q,25+slot,q)]*(q+1)
            else:
                caps = [min(guide.invoice(q,25+slot,x) for x in range(n+1))
                        for n in range(q+1)]
            fees = guide.menu(slot,bool(far),2)
            print(*caps,len(fees))
            for h,row in fees.items():
                print(h,*row,''.join(str(guide.code(q,slot,h,r)) for r in range(1,513)))


if __name__ == '__main__':
    if sys.argv[1]=='moments':
        t = mm.differences(mm.numerators(mm.ROOT,28),28)
        assert mm.digest(t)=='671e4e17b019fc6ec81b3d97e949d9d8fb350e58b25542924e6d98ad10c90dae'
        data = [[t.get((c,j),0) for j in range(29)] for c in range(6)]+[[mm.DEN]+[0]*28]
        print(json.dumps(data))
    elif sys.argv[1]=='table':
        for row in json.loads(Path(sys.argv[2]).read_text()):
            print(*(x/mm.DEN for x in row))
        for m in range(29):
            f = factorial(m)
            print(((1 << (32*m))+f-1)//f/(1 << (32*m)))
    else:
        for arg in sys.argv[1:]:
            menus(int(arg))
