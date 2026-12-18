"""Grant all digits following an interior first failure through its next boundary."""
from pathlib import Path
import tempfile, subprocess, sys
raw=Path(sys.argv[1]).resolve()
with tempfile.TemporaryDirectory()as d:
 w=Path(d)
 # Produce the ordinary corrected rank tables and a special partial version.
 s=Path('offblock_normalize.py').read_text().split('# Rebuild')[0]
 sys.argv=['offblock_normalize.py',str(raw),d]
 exec(s)
 p=Path('offblock_rank.py').read_text().split('for block,start in')[0]
 p=p.replace("exec(p.split('def run():')[0])", r"""p=p.replace('+a*2**(j+1)','+a').replace("locals().get('last',3)",'failed')
p=p.replace('  for j in range(4):\n   z=np.concatenate','  for j in range(failed+1,4):z=np.broadcast_to(np.take(z,[-1],axis=j),z.shape)\n  for j in range(4):\n   z=np.concatenate')
# A new activation beyond the first failure is needed only when it survives to s.
p=p.replace('+=16*((Q[:,j]<0)*r+boost*test(j,j+1))+a','+=(16*((Q[:,j]<0)*r+boost*test(j,j+1))+a) if j<=failed else 0')
exec(p.split('def run():')[0])""")
 exec(p)
 with (path/'rank.dat').open('w')as f:
  for block,start in [(1,3),(1,2),(1,1),(2,0)]:
   spec=seq[block];r=sum(spec[2])
   for fail in (2,1,0):
    for mask in range(0,16,1<<start):
     if mask&(2<<fail):continue
     for out in range(2):
      if out or mask>>(fail+1):
       print(0,r,file=f)
       continue
      terms=signed(spec,start,2,(mask>>1)|(1<<fail),mask,fail)
      print(len(terms),r,file=f)
      for t in terms:print(*t,file=f)
 s=Path('offblock_advanced.cpp').read_text().replace('j<6;j++','j<8;j++').replace('offblock_rank.dat',str(path/'rank.dat')).replace('end<=1;end++','end<=0;end++')
 (path/'p.cpp').write_text(s)
 subprocess.run(['clang++','-std=c++17','-O3',str(path/'p.cpp'),'-o',str(path/'x')],check=True)
 def worker(i):
  with (path/'fixed.in').open()as data,(path/f'chunk{i}').open('w')as out:
   subprocess.run([str(path/'x'),'3','3',str(i)],stdin=data,stdout=out,check=True)
 from concurrent.futures import ThreadPoolExecutor
 import shutil
 with ThreadPoolExecutor(3)as pool:list(pool.map(worker,range(3)))
 for i in range(3):
  with (path/f'chunk{i}').open()as f:shutil.copyfileobj(f,sys.stdout)
