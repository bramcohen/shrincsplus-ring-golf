"""Coarsen tags at ordinary Walk destinations, keeping starts exact."""
from pathlib import Path
import os
import shlex
import subprocess
import sys
import tempfile

sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
import SourceHotCap2752 as H


def source():
    code = H.generate(True)
    old = 'index({s, c - s, x, rem, t, tx, tr})'
    assert code.count(old)==1
    return code.replace('int cut;', '''int cut, policy, ageLimit;
int project(int age, int t) {
  if (!age) return 0;
  if (age == 1 && t == 3) t = 2;
  if (age < ageLimit) return t;
  if (policy == 1) return t == 3 ? 2 : t;
  if (policy == 2) return t ? 2 : 0;
  if (policy == 3) return t >= 2 ? 2 : 1;
  if (policy == 4) return 2;
  return t;
}''').replace('cut=atoi(argv[3]);','cut=atoi(argv[3]); policy=atoi(argv[4]); ageLimit=atoi(argv[5]);').replace(
        old,'index({s, c - s, x, rem, project(c-s,t), project(x,tx), project(rem,tr)})')


def run(q,cases,src,exe):
    for case in cases:
        p,t=map(int,case.split(','))
        assert 0<=p<=4 and 1<=t<=28
        src.seek(0)
        data=subprocess.run([exe,"6","5","1",str(p),str(t)],stdin=src,
                            stdout=subprocess.PIPE,check=True)
        H.env.report(q,p,t,data.stdout)


if __name__ == "__main__":
    q=int(sys.argv[2])
    assert __debug__ and 6<=q<=28
    with tempfile.TemporaryDirectory() as directory:
        path=Path(directory)/"tags.cpp"
        path.write_text(source())
        exe=path.with_suffix("")
        compiler=shlex.split(os.environ.get("CXX","c++"))
        subprocess.run(compiler+["-O3","-std=c++20","-I",H.HERE,path,"-o",exe],check=True)
        with tempfile.TemporaryFile("w+",encoding="ascii") as src:
            H.env.bill.source.output(q,src)
            run(q,sys.argv[3:],src,exe)
