"""Count groups of independent kernel decisions in the PC stream partition."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from ReaderSlices2752 import main,CAP

if __name__=='__main__':
    sample = 'private theorem t9999 : Quad p999 999 := by apply four <;> decide +kernel\n#print axioms t9999\n'
    print('head and audit',len(sample.encode()),'with tuple entry',len((sample+'t9999,').encode()))
    sizes = main()
    for width in (1,2,4,8):
        groups = [(n+CAP[k]*width-1)//(CAP[k]*width) for (k,*_),n in sizes.items()]
        assert len(groups)<=1000 and max(groups)<=1000 and sum(groups)<=10000
        print(width,len(groups),sum(groups),max(groups),sum(groups)*112,7831*80-sum(groups)*112)
