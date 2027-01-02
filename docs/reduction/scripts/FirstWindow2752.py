"""One window condition for the Interior and Heavy First routes."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0,str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarlyWave as wave
from LateLeastFrame2752 import decode


def run():
    old = '1a72f82bd73ed78793bd58ca454b82a85abbea00'
    path = 'src/Alias29WaveNumbers.lean'
    words = subprocess.check_output(['git','show',old+':'+path])
    current = Path(path).read_text()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root/'src').mkdir()
        (root/path).write_bytes(words)
        wave.__file__ = str(root/'docs/reduction/scripts/wave.py')
        for q in range(3,46):
            z = wave.cap(q)
            now = re.search(r'def cap'+str(max(28,q))+r' : ℕ := \(eval% B "([^"]*)"',current)
            assert z == decode(now[1])
            K = wave.known(q)
            n = 28 if q<=28 else 26
            C = [max(K[j+10+h] for j in range(n))+q*(2**h-1) for h in range(2,7)]
            last = 28 if q<=28 else 36
            for j in range(last):
                for h in range(2,7):
                    r = min(h,36-j)
                    assert (K[j+10+r]+q*(2**r-1))*2**(h-r)<=C[h-2]
            extra = []
            if q<=28:
                extra = [max((K[j+10+r]+q*(2**r-1))*2**(h-r)
                             for j in range(28,32) for r in [min(h,36-j)]) for h in range(2,7)]
                for j in range(28,32):
                    for h in range(2,7):
                        r = min(h,36-j)
                        assert j+10+r<=46
                        assert (K[j+10+r]+q*(2**r-1))*2**(h-r)<=extra[h-2]
                if q==18:
                    assert (C[0],K[40],extra[0])==(173,120,174)
            print(q,last,*C,*extra,flush=True)


if __name__=='__main__':
    run()
