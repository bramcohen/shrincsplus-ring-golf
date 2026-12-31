"""Instrument projected panel, fee, rank and terminal work on a combined replay."""
from pathlib import Path
import os
import shlex
import subprocess
import sys
import tempfile

sys.path.insert(0,str(Path(__file__).resolve().parent))
import WalkCombinedAge2752 as J


def source():
    code=J.code()
    edits=[
        ("int shareFrom;", """#include <unordered_set>
int shareFrom;
using Seen=std::unordered_set<uint64_t>;
Seen rankSites, terminalSites;
long long maskPairs=0,feeRows=0,feeCells=0,hotWords=0,joins=0,dots=0,rawDots=0;"""),
        ("assert(a.size() + L <= b.size());","++maskPairs; assert(a.size() + L <= b.size());"),
        ("Bound sum[N]{};", "++feeRows; feeCells+=L+1; Bound sum[N]{};"),
        ("      prices(s);","      hotWords+=8; prices(s);"),
        ("V &dest = joined[key(k, e, l, off, x, tx)][d <= 1];",
         """if((off==2 && tx<=1) || (off!=2 && projTag(x,tx)==tx)) ++joins;
            V &dest = joined[key(k, e, l, off, x, tx)][d <= 1];"""),
        ("for (auto [e, l, g] : refined(7, w, off==2))", """bool paid[N]{};
    for (auto [e, l, g] : refined(7, w, off==2))"""),
        ("const auto &weights = cold(n, (off!=2", """++rawDots;
        if(e+l<threshold || !paid[e+l]){
          ++dots;
          int y0=(off!=2 && w.y==capY) ? n : min(n,w.y);
          int z0=z ? ((off!=2 && w.z==capZ) ? n : min(n,w.z)) : 0;
          auto canon=[](int count,int t){return count==0?0:(count==1&&t==3?2:t);};
          terminalSites.insert(key(w.k+e+l,e+l>=threshold?31:e+l,l,off,w.x,w.tx,z,
                                   y0,canon(y0,w.ty),z0,canon(z0,w.tz)));
        }
        const auto &weights = cold(n, (off!=2"""),
        ("total += amount * g * base[7][w.k][e + l];","paid[e+l]=true; total += amount * g * base[7][w.k][e + l];"),
        ("Bound z = panel[at + mode] * base[b][k][r];","""if(!terms[a][mode][k][e][l].empty())
                      rankSites.insert(key(b,a,mode,c,r>=threshold?31:r,l,min(x,capY),
                                           min(rem,capZ),projTag(x,tx),projTag(rem,tr)));
                    Bound z = panel[at + mode] * base[b][k][r];"""),
        ("  cout.flush(); }", """  cerr << "counts " << q << " " << rankSites.size()
       << " " << maskPairs << " " << feeRows << " " << feeCells << " " << hotWords
       << " " << joins << " " << rawDots << " " << dots << " " << terminalSites.size() << endl;
  cout.flush(); }""")]
    head,tail=code.split("int cut, capY",1)
    for old,new in edits:
        if old=="int shareFrom;":
            assert head.count(old)==1
            head=head.replace(old,new)
        else:
            assert tail.count(old)==1,old
            tail=tail.replace(old,new)
    return head+"int cut, capY"+tail


def probe(q,src,exe):
    with tempfile.TemporaryFile("w+",encoding="ascii") as dst:
        J.P.pool(q,src,dst,7,0)
        J.run(q,["5,5,3,2"],dst,exe)


if __name__=="__main__":
    q=int(sys.argv[2])
    assert __debug__ and 6<=q<=28
    with tempfile.TemporaryDirectory() as directory:
        path=Path(directory)/"sites.cpp"
        path.write_text(source())
        exe=path.with_suffix("")
        compiler=shlex.split(os.environ.get("CXX","c++"))
        subprocess.run(compiler+["-O3","-std=c++20","-I",J.H.HERE,path,"-o",exe],check=True)
        with tempfile.TemporaryFile("w+",encoding="ascii") as src:
            J.H.env.bill.source.output(q,src)
            src.seek(0)
            probe(q,src,exe)
