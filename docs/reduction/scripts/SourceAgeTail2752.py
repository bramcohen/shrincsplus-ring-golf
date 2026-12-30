"""Replay upper prices using the saturated older ages in SourceAgeTail2752."""
from collections import defaultdict
from hashlib import sha256
from math import ceil
from pathlib import Path
import argparse
import os
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import Uniform2754WorkerThreeWalkBill2752 as bill


def generate(caps):
    src = (HERE / "Uniform2754WorkerThreeWalkBill2752.cpp").read_text()
    def replace(old, new):
        nonlocal src
        assert src.count(old) == 1, old
        src = src.replace(old, new)

    replace('struct Width : Run {', '''
int cut;
Word coarsen(Word w) {
    int n=q-w.k-w.x;
    if(w.k+w.x+w.y+w.z >= cut && n>0) {
      w.y=n; w.z=n;
    }
    return w;
}
struct Width : Run {''')
    replace('for (int age = 2; age <= 3; ++age) {','''if (w.y+w.z > n) {
      int fours=(w.ty>=2)+(w.tz>=2);
      int twos=(w.ty==1||w.ty==2)+(w.tz==1||w.tz==2);
      for(int i=0;i<n;i++){
        int a = i<fours ? 4 : i<fours+twos ? 2 : 1;
        p.push(unit*a,unit*a);
      }
      return it->second=p.row();
    }
    for (int age = 2; age <= 3; ++age) {''')
    replace('Bound terminal(int off, Word w) {','Bound terminal(int off, Word w) {\n    w = coarsen(w);')
    replace('refined(b, w);','refined(b, coarsen(w));')
    replace('add(0, y, ty, young(b, n - y, y, ty, it->second), factor);','''for (int z=0; z<=n-y; ++z)
                  for(int t=0;t<2;t++)
                    if (Bound val=it->second[z][t])
                      { Word j=coarsen({k,x,y,z,tx,ty,t}); add(0,j.y,j.ty,refined(b,j),factor*val); }''')
    replace('add(1, y, ty, row','add(1, coarsen(w).y, coarsen(w).ty, row')
    replace('add(2, y, ty, row','add(2, coarsen(w).y, coarsen(w).ty, row')
    replace('Bound z = run.evaluate();\n    cout << z.m << " " << z.e << "\\n";','''for(int cap: {CAPS}) {
      if(cap>=q) break;
      bill::cut=cap;
      auto copy=run;
      Bound z = copy.evaluate();
      cout << width << " " << cap << " " << z.m << " " << z.e << endl;
    }''')
    return src.replace("CAPS", ",".join(map(str, caps)))


def audit(q, caps, f):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "tail.cpp"
        exe = path.with_suffix("")
        path.write_text(generate(caps))
        compiler = shlex.split(os.environ.get("CXX", "c++"))
        subprocess.run(compiler + ["-O3", "-std=c++20", "-I", HERE, path, "-o", exe],
                       check=True)
        result = subprocess.run([exe], stdin=f, check=True, stdout=subprocess.PIPE)
    print("replay sha256", sha256(result.stdout).hexdigest())
    seen = set()
    totals = defaultdict(int)
    for row in result.stdout.splitlines():
        a, c, m, e = map(int, row.split())
        assert (a,c) not in seen
        seen.add((a,c))
        totals[c] += ceil(bill.width_price(q, 8 << a, (m,e)))
    assert seen == {(a,c) for a in (1,2,3) for c in caps}
    baseline = sum(ceil(bill.width_price(q,u,p))
                   for u,p in zip(bill.WIDTHS,bill.UPPER[q],strict=True))
    for c in caps:
        print(q, c, totals[c], totals[c]-baseline)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int, choices=range(6,29))
    parser.add_argument("caps", type=int, nargs="+")
    parser.add_argument("--input", type=Path)
    args = parser.parse_args()
    assert __debug__ and all(0 <= c < args.q for c in args.caps)
    assert args.caps == sorted(set(args.caps))
    if args.input:
        with args.input.open() as f:
            assert int(f.readline().split()[0]) == args.q
            f.seek(0)
            audit(args.q, args.caps, f)
    else:
        with tempfile.TemporaryFile("w+",encoding="ascii") as f:
            bill.source.output(args.q, f)
            f.seek(0)
            audit(args.q, args.caps, f)
