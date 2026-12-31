"""Price age caps, width sharing and panel pooling in the same Walk."""
from fractions import Fraction
from hashlib import sha256
from math import ceil
from pathlib import Path
import os
import shlex
import subprocess
import sys
import tempfile

sys.path.insert(0,str(Path(__file__).resolve().parent))
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
import WalkAgeCaps2752 as A
import WalkFrontPools2752 as P
from Uniform2754WorkerThreeSixInputs import scale

H=A.H
B=H.env.bill


def code():
    s=A.source()
    include='#include "Uniform2754WorkerThreeHighWalk.cpp"'
    base=(H.HERE/"Uniform2754WorkerThreeHighWalk.cpp").read_text()
    assert s.count(include)==1
    s='#include <sstream>\nint shareFrom;\n'+s
    for key,repl in [
        ('cin >> den[b] >> num[b];','''cin >> den[b] >> num[b];
      if (b>=shareFrom && b<=4) {
        den[b]=(b==2 ? 4096 : b==3 ? 8192 : 131072)*15;
        num[b]=b==2 ? 16 : b==3 ? 31 : 481;
      }'''),
        ('  for (int width = 1; width <= 3; ++width) {','''  string memory((istreambuf_iterator<char>(cin)),istreambuf_iterator<char>());
  stringbuf buffer(memory,ios::in);
  auto *orig=cin.rdbuf(&buffer);
  cin.clear();
  for(int i=4; i+3<argc; i+=4){
    capY=atoi(argv[i]); capZ=atoi(argv[i+1]);
    tagAt=atoi(argv[i+2]); shareFrom=atoi(argv[i+3]);
    finalCache.clear();
    cin.seekg(0);
    for (int width = 1; width <= 3; ++width) {'''),
        ('  int check;','  cout.flush(); }\n  int check;'),
        ('  assert(cin.eof());','  assert(cin.eof()); cin.rdbuf(orig);')]:
        if key.startswith("cin >>"):
            assert base.count(key)==1
            base=base.replace(key,repl)
            continue
        assert s.count(key)==1,key
        s=s.replace(key,repl)
    return s.replace(include,base)


def run(q,cases,src,exe):
    args=[exe,"6","5","1"]
    for case in cases:
        a,b,t,j=map(int,case.split(","))
        assert 2<=t<=b<=a<=29 and 2<=j<=5
        args.extend(case.split(","))
    src.seek(0)
    proc=subprocess.Popen(args,stdin=src,stdout=subprocess.PIPE)
    for case in cases:
        j=int(case.split(",")[-1])
        data=b"".join(proc.stdout.readline() for _ in range(3))
        total=0
        for u,row in zip(B.WIDTHS,data.splitlines(),strict=True):
            pair=tuple(map(int,row.split()))
            correction=Fraction(1)
            for step in range(j,5):
                correction*=Fraction(scale(u,step)[0],scale(16,step)[0])**q
            total+=ceil(B.width_price(q,u,pair)*correction)
        old=sum(ceil(B.width_price(q,u,p)) for u,p in zip(B.WIDTHS,B.UPPER[q],strict=True))
        print(q,case,total,total-old,sha256(data).hexdigest(),flush=True)
    assert proc.wait()==0


if __name__=="__main__":
    q,cut=map(int,sys.argv[2:4])
    assert __debug__ and 6<=q<=28 and cut>=0
    with tempfile.TemporaryDirectory() as directory:
        path=Path(directory)/"joint.cpp"
        path.write_text(code())
        exe=path.with_suffix("")
        compiler=shlex.split(os.environ.get("CXX","c++"))
        subprocess.run(compiler+["-O3","-std=c++20","-I",H.HERE,path,"-o",exe],check=True)
        with tempfile.TemporaryFile("w+",encoding="ascii") as src:
            H.env.bill.source.output(q,src)
            if not cut:
                run(q,sys.argv[4:],src,exe)
            else:
                with tempfile.TemporaryFile("w+",encoding="ascii") as dst:
                    src.seek(0)
                    P.pool(q,src,dst,cut,0)
                    run(q,sys.argv[4:],dst,exe)
