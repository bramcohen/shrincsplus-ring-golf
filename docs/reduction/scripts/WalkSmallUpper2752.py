"""Independently test the small triples with rounded-up Walk arithmetic."""
from hashlib import sha256
from pathlib import Path
import sys
import subprocess
import tempfile

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
import Uniform2754WorkerThreeWalkBill2752 as bill
from Uniform2754WorkerThreeSixPrefix import settings

def check(q,pairs,ticks):
    assert len(pairs)==3 and bill.WIDTHS==(16,32,64)
    for u,(m,e),n in zip(bill.WIDTHS,pairs,ticks):
        assert settings(u,q)==(1,1) and 2**63<=m<2**64 and e>=0
        w=bill.weight(u,q)
        a=10**9*(m<<e)*w.numerator
        b=bill.D*bill.deck(u,1,q)*w.denominator
        assert b>0 and (n-1)*b<a<=n*b
    return (' '.join(map(str,[q]+[v for pair in pairs for v in pair]))+'\n').encode()

if __name__=='__main__':
    assert __debug__
    rows=[(5,1,1),(724,40,1),(18755,1081,9)]
    digest=sha256()
    with tempfile.TemporaryDirectory() as tmp:
        cpp=Path(tmp)/'test.cpp'
        src=(here/'Uniform2754WorkerThreeWalkBill2752.cpp').read_text()
        assert src.count('cin && 6 <= q')==1
        cpp.write_text(src.replace('cin && 6 <= q','cin && 3 <= q'))
        exe=Path(tmp)/'test'
        subprocess.run(['c++','-O3','-std=c++20','-I',str(here),str(cpp),'-o',str(exe)],check=True)
        for q,row in enumerate(rows,3):
            with tempfile.TemporaryFile('w+') as f:
                bill.source.output(q,f)
                f.seek(0)
                out=subprocess.check_output([str(exe)],stdin=f,text=True)
            pairs=[tuple(map(int,l.split())) for l in out.splitlines()]
            digest.update(check(q,pairs,row))
    print('Audit',digest.hexdigest())
