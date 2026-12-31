"""Saturate two Walk ages separately after ordinary deposits."""
from pathlib import Path
import os
import shlex
import subprocess
import sys
import tempfile

sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
import SourceHotCap2752 as H


def source():
    code=H.generate(True)
    for a,b in [
        ("int cut;", """int cut, capY, capZ, tagAt;
int projTag(int n,int tag) {
  if(n>=tagAt) return 2;
  if(n==1 && tag==3) return 2;
  return tag;
}"""),
        ("cut=atoi(argv[3]);","cut=atoi(argv[3]); capY=atoi(argv[4]); capZ=atoi(argv[5]); tagAt=atoi(argv[6]);"),
        ("index({s, c - s, x, rem, t, tx, tr})",
         "index({s,c-s,min(x,capY),min(rem,capZ),projTag(c-s,t),projTag(x,tx),projTag(rem,tr)})"),
        ("refined(int b, Word w)", "refined(int b, Word w, bool directStart=false)"),
        ("key(b, n, w.y, w.z, w.ty, w.tz)", "key(directStart ? 0 : b, n, w.y, w.z, w.ty, w.tz)"),
        ("for (int i = w.y + w.z; i < n; ++i)\n      p.push(num[b], num[b]);", """for (int i = w.y + w.z; i < n; ++i)\n      if (!directStart && (w.y==capY || w.z==capZ))
        p.push(unit,unit);
      else
        p.push(num[b],num[b]);"""),
        ("refined(7, w)", "refined(7, w, off==2)"),
        ("cold(n, w.y, z ? w.z : 0, w.ty, z ? w.tz : 0)",
         """cold(n, (off!=2 && w.y==capY) ? q-w.k-w.x : w.y,
          z ? ((off!=2 && w.z==capZ) ? q-w.k-w.x : w.z) : 0,
          w.ty, z ? w.tz : 0)""")]:
        assert code.count(a)==1, a
        code=code.replace(a,b)
    return code


def run(q,cases,src,exe):
    for case in cases:
        y,z,t=map(int,case.split(','))
        assert 2<=t<=z<=y<=29
        src.seek(0)
        data=subprocess.run([exe,"6","5","1",str(y),str(z),str(t)],stdin=src,
                            stdout=subprocess.PIPE,check=True)
        H.env.report(q,case,"ages",data.stdout)


if __name__=="__main__":
    q=int(sys.argv[2])
    assert __debug__ and 6<=q<=28
    with tempfile.TemporaryDirectory() as directory:
        path=Path(directory)/"ages.cpp"
        path.write_text(source())
        exe=path.with_suffix("")
        compiler=shlex.split(os.environ.get("CXX","c++"))
        subprocess.run(compiler+["-O3","-std=c++20","-I",H.HERE,path,"-o",exe],check=True)
        with tempfile.TemporaryFile("w+",encoding="ascii") as src:
            H.env.bill.source.output(q,src)
            run(q,sys.argv[3:],src,exe)
