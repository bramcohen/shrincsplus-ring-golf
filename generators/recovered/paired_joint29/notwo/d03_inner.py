"""Immediate-only bound with one extra deferred alias per paired cohort."""
from pathlib import Path
import tempfile,sys,os
os.chdir(Path(__file__).resolve().parent)
with tempfile.TemporaryDirectory() as tmp:
 work=Path(tmp)
 sys.argv=['d03_split.py',tmp]
 base=Path('d03_split.py').read_text()
 assert base.count("old+np.array([16*r,0])")==1
 adjusted=base
 (work/'inner.py').write_text(adjusted)
 exec(adjusted.split("subprocess.run(['clang++'")[0])
 body=Path('d03_recovery.py').read_text().replace("Path('d03_split.py')","(work/'inner.py')")
 exec(body.split("(out/'recovery.cpp')")[0])
 sub('dy=ty==1,dz=tz==1','dy=ty==1||(ty==2&&y>=2),dz=tz==1||(tz==2&&z>=2)')
 sub('newer?0:y-dy][z-(tz>0)+newer*(y-1)][l-z][marked]', 'y-dy-newer][z-(tz==2)-dz][l-z][newer]')
 sub('a<=l+newer*y','a<=l+newer')
 sub('*(8*(z-1)+4*l))','*(8*(z-1)+4*l)+(marked&&z>=2?4*(2*(z-2)+8+l):0))')
 a=s.index('      R u=w[a][b];')
 b=s.index('      B[rank5',a)
 s=s[:a]+'''      auto p=[&](int j,int h){
       if(j<0||h<0)return R(0);
       R cost=w[j][h];
       if(h&&dy)cost+=w[j][h-1]/1024;
       return cost;
      };
      auto one=[&](int j,int h){
       R cost=p(j,h);
       if(dz)cost+=(2*p(j-1,h)+p(j,h-1))/2048;
       return cost;
      };
      R u=one(a,b);
      if(tz==2)u+=(4*one(a-1,b)+one(a,b-1))/2048;
'''+s[b:]
 a=s.index('   auto base=')
 b=s.index('   int n=ix[k]',a)
 s=s[:a]+'''   int tracked=alias+marked+(marked&&z>=2);
   auto guard=[&](int slots){
    auto val=tight[k][slots][l];
    if(tracked==1){
     val.m=2*val.m-tight[k][slots-1][l].m;
     val.s=2*val.s-tight[k][slots-1][l].s;
    }
    if(tracked==2){
     val.m=4*val.m-4*tight[k][slots-1][l].m+tight[k][slots-2][l].m;
     val.s=4*val.s-4*tight[k][slots-1][l].s+tight[k][slots-2][l].s;
    }
    return val;
   };
   auto base=guard(z);
   if(newer){
    auto more=guard(z+1);
    base.m=4*more.m-3*base.m;
    base.s=4*more.s-3*base.s;
   }
'''+s[b:]
 exec("(out/'recovery.cpp')"+body.split("(out/'recovery.cpp')")[1])
