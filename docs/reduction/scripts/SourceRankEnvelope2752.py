"""Replay upper prices using SourceRankEnvelope2752."""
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


def generate():
    src = (HERE / "Uniform2754WorkerThreeWalkBill2752.cpp").read_text()
    def replace(old, new):
        nonlocal src
        assert src.count(old) == 1, old
        src = src.replace(old, new)

    replace('namespace bill {','''
int threshold, alpha;
void maximize(Bound &x, Bound y){
 if(y && (!x || y.e>x.e || (y.e==x.e && y.m>x.m))) x=y;
}
namespace bill {''')
    replace('    while (targets--) {','''    map<array<int,3>,Bound> upper;
    while (targets--) {''')
    replace('g.masks[s].push_back({k, e, l, off, readBound()});','''if(e+l<threshold) g.masks[s].push_back({k,e,l,off,readBound()});
      else maximize(upper[{s,alpha?0:k,off}],readBound().shift(-alpha*(e+l)));''')
    replace('    g.accumulate();','''    for(auto [coords,v]:upper) {
      auto [s,k,off]=coords;
      g.masks[s].push_back({k,g.c-k,0,off,v});
    }
    g.accumulate();''')
    replace('auto it = joined.find(key(w.k, e, l, off, w.x, w.tx));','''if(e+l>=threshold) { e+=l; l=0; g=g.shift(alpha*e); }
      auto it = joined.find(key((alpha&&e>=threshold)?0:w.k, e+((alpha&&e>=threshold)?w.k:0), l, off, w.x, w.tx));''')
    replace('size * id + slot(e, l)','size * id + (e+l>=threshold ? slot(e+l,0) : slot(e,l))')
    replace('  bill::indexStates();','''  for (int a=1;a<=4;a++)
    for(int mode=0;mode<3;mode++)
      for(int k=0;k<=q;k++)
        for(int n=threshold;k+n<=q;n++) {
          Bound upper[2][29][4]{};
          for(int e=0;e<=n;e++){
            auto &z=terms[a][mode][k][e][n-e];
            Bound sums[2][29][4]{};
            for(auto [h,s,t,v]:z) sums[h][s][t]+=v;
            for(int h=0;h<=1;h++)for(int s=0;s<=k+n;s++)for(int t=0;t<4;t++)
              maximize(upper[h][s][t],sums[h][s][t]);
            z.clear();
          }
          auto &z=terms[a][mode][k][n][0];
          for(int h=0;h<=1;h++)for(int s=0;s<=k+n;s++)for(int t=0;t<4;t++)
            if(auto v=upper[h][s][t]) z.push_back({h,s,t,v});
        }
  if(alpha)
    for(int a=1;a<=4;a++)
      for(int mode=0;mode<3;mode++)
        for(int c=threshold;c<=q;c++) {
          Bound upper[2][29][4]{};
          for(int k=0;k<=c-threshold;k++){
            auto &z=terms[a][mode][k][c-k][0];
            for(auto [h,s,t,v]:z) maximize(upper[h][s][t],v.shift(-alpha*(c-k)));
            z.clear();
          }
          for(int k=0;k<=c-threshold;k++){
            auto &z=terms[a][mode][k][c-k][0];
            for(int h=0;h<=1;h++)for(int s=0;s<=c;s++)for(int t=0;t<4;t++)
              if(auto v=upper[h][s][t]) z.push_back({h,s,t,v.shift(alpha*(c-k))});
          }
        }
  bill::indexStates();''')
    replace('int main() {','int main(int argc,char **argv) {\n  threshold=atoi(argv[1]); alpha=atoi(argv[2]);')
    return src


def audit(q, tests, f):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "rank.cpp"
        exe = path.with_suffix("")
        path.write_text(generate())
        compiler = shlex.split(os.environ.get("CXX", "c++"))
        subprocess.run(compiler + ["-O3", "-std=c++20", "-I", HERE, path, "-o", exe],
                       check=True)
        for h,alpha in tests:
            f.seek(0)
            run = subprocess.run([exe,str(h),str(alpha)],stdin=f,
                                 stdout=subprocess.PIPE,check=True)
            report(q,h,alpha,run.stdout)


def report(q,h,alpha,out):
    rows = [tuple(map(int,row.split())) for row in out.splitlines()]
    def total(pairs):
        return sum(ceil(bill.width_price(q,u,p))
                   for u,p in zip(bill.WIDTHS,pairs,strict=True))
    value = total(rows)
    print(q,h,alpha,value,value-total(bill.UPPER[q]),sha256(out).hexdigest(),flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int, choices=range(6,29))
    parser.add_argument("tests", nargs="+", help="threshold,shift")
    parser.add_argument("--input", type=Path)
    args = parser.parse_args()
    tests = [tuple(map(int,x.split(","))) for x in args.tests]
    assert __debug__ and all(1 <= h <= args.q and 0 <= a <= 16 for h,a in tests)
    if args.input:
        with args.input.open() as f:
            assert int(f.readline().split()[0]) == args.q
            audit(args.q, tests, f)
    else:
        with tempfile.TemporaryFile("w+",encoding="ascii") as f:
            bill.source.output(args.q, f)
            audit(args.q, tests, f)
