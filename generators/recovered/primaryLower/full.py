"""Rebuild the projected prefix with the smaller physical counts."""
from pathlib import Path
import sys,re,subprocess
X=Path(sys.argv[1]).resolve()
P=Path('/tmp/high_extend/norm')
s=Path('pack_high_more0.cpp').read_text()
s=re.sub(r'for\(int id:\{[\d,]+\}\)','for(int id:{'+','.join(str(u*100+q)for q in map(int,sys.argv[2:])for u in (16,32,64))+'})',s)
s=s.replace('j<10;j++','j<8;j++').replace('if(j==9)cerr','if(j==7)cerr').replace('j<40;j++','j<28;j++').replace('if(j==9)continue','if(j==7)continue').replace('-140+max(0,(q-30)/3)','-182')
(X/'moment.cpp').write_text(s)
subprocess.run(['c++','-std=c++17','-O3','-I'+str(P),X/'moment.cpp','-o',X/'moment'],check=True)
with (P/'mom.in').open()as f,(X/'moments').open('w')as out:subprocess.run([X/'moment'],stdin=f,stdout=out,cwd=P,check=True)
