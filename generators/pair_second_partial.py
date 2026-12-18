"""Interior transfer with successive tests up to the next direct failure."""
from pathlib import Path
src=Path('pair_second_prefix.py').read_text()
src=src.replace('last_axis=failed','last_axis=stop').replace('3)",\'failed\'','3)",\'stop\'').replace('range(failed+1,4)','range(stop+1,4)').replace('if j<=failed else 0','if j<=stop else 0')
src=src.replace('for out in range(2):','for out in range(4):').replace('if out or mask>>(fail+1):','if out>3-fail or mask>>(fail+1):')
src=src.replace('      terms=signed(spec,start,2,(mask>>1)|(1<<fail),mask,fail)','''      stop=fail+out if out else 3
      terms=signed(spec,start,2,(mask>>1)|(1<<fail)|((1<<stop)if out else 0),mask,fail)''')
src=src.replace(" (path/'p.cpp').write_text(s)", """ s=s.replace('Z[5][4][2][2]','Z[5][4][2][4]').replace('M[4][2][52360]','M[4][4][52360]').replace('for(int lag=1;lag<=3;lag++)for(int out=0;out<2','for(int lag=1;lag<=3;lag++)for(int out=0;out<=lag').replace('end<=0;end++','end<=lag;end++')
 s=s.replace('for(int out=0;out<2;out++){\\n  if(mask&','for(int out=0;out<4;out++){\\n  if(mask&')
 (path/'p.cpp').write_text(s)""")
src=src.replace("'3','3',str(i)","'3','4',str(i)").replace('Executor(3)','Executor(4)').replace('range(3)','range(4)')
exec(src)
