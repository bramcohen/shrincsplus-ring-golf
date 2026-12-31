"""Recover the eleven FastPairs scalar batches by projection of the histogram batches."""
from pathlib import Path
import re
import runpy

assert __debug__
p = runpy.run_path(str(Path(__file__).with_name("ReaderGuardHist2752.py")))
B = 1<<24
N = 628
targets = [(int(i),int(n),int(v)) for i,n,v in re.findall(
    r"^theorem batch\d+ : block (\d+) (\d+) = (\d+) := by decide \+kernel$",p["src"],re.M)]
assert len(targets)==11
total = 0
for z,(lo,n,v) in zip(p["values"],targets,strict=True):
    assert z<B**N
    mass = sum(p["counts"][lo:lo+n])*255
    cols = [[(z>>(48*j+24*r))%B for j in range(314)] for r in range(2)]
    assert list(map(sum,cols))==[16*mass,96*mass]
    assert 112*mass<=112*255**2<B
    val = sum(w*j*(1020-j)*(1<<(64*r)) for r,col in enumerate(cols) for j,w in enumerate(col))
    assert val==v
    total += val
assert total==71034368512+(129751688324<<64)
print(len(targets),len(targets)*N,112*255**2,total)
