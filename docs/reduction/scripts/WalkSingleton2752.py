"""Count quotient panels and check the singleton cold-lane equality."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeWalkFees import cold
def tags(x):
    return 1 if not x else 3 if x==1 else 4

def main():
    assert __debug__
    panels=fresh=second=reset=original=0
    for q in range(6,29):
        for c in range(6,q+1):
            for x in range(q-c+1):
                for r in range(q-c-x+1):
                    original+=(1+3*(x>0))*(1+3*(r>0))
                    panels+=tags(x)*tags(r)
                    second+=tags(x)*(1+(r>0))
                    fresh+=(1+(x>0))*(1+(r>0))
                    reset+=(x==0)*(1+(r>0))
    assert original==186484 and fresh==50876
    products=3*(2*fresh+3*second+reset+4*(3*panels+fresh))
    print(original,panels,second,fresh,reset,products,9460176-products)
    for i in (30,45,60):
        print(i,2*i*(9460176-products))
    checked=0
    for n in range(29):
        for y in range(29):
            for t in range(4):
                assert cold(n,y,1,t,2)==cold(n,y,1,t,3)
                assert cold(n,1,y,2,t)==cold(n,1,y,3,t)
                checked+=2
            cold.cache_clear()
    print(checked)
if __name__=='__main__':
    main()
