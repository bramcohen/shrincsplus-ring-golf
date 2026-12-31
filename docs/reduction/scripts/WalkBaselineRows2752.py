"""Distribute the baseline G4.2 inventory and broad-loop model over 69 rows."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from LowBillDimensions2752 import family, MAIN, SOURCE


def products(q):
    return sum((1+3*(x>0))*(1+4*(q-x-c))*sum(n+1 for n in range(6,c+1))
               for x in range(q+1) for c in range(6,q-x+1))


if __name__=="__main__":
    family(MAIN,"guards",("Uniform2752WalkGuard",))
    family(SOURCE,"source",("Source",))
    size=time=0
    for q in range(6,29):
        for i,u in enumerate((16,32,64)):
            row=(q-6)*3+i
            share=7590+int(row<65)
            us=products(q)*6*6*60
            size+=share
            time+=us
            print(q,u,share,us,7)
    assert size==523775 and time==64452348000
