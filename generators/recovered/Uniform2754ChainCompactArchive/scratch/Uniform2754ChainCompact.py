from pathlib import Path
import csv,subprocess,sys,os,tempfile
from concurrent.futures import ThreadPoolExecutor
# standalone experiment. Generate a small instrumentation overlay for the native numerical replay.
src=Path('uniform2754_chain.cpp').read_text()
src=src.replace('struct DP {','''long long states=0, terms=0, fills=0, edges=0, hot=0; int S=0;
struct DP {''')
src=src.replace('if(j==11){v=terminal','''if(j==11){v=terminal''')
src=src.replace('int s=shape(j),len=min(4,s);\n  R r=', '''if(k+x+y+h+w>S){v.fill(tail[j][k]*pow(lambda,x+y+h)*pow(sqrt(lambda),w));return v;}
  states++;
  int s=shape(j),len=min(4,s);
  R r=''')
src=src.replace('bool second=','terms++;bool second=')
src=src.replace('auto fill=[&](int role, Bill&g,int t,int l){','''auto fill=[&](int role, Bill&g,int t,int l){fills++;''')
src=src.replace('auto &dst=step','''edges++;
    auto &dst=step''')
src=src.replace('if(e.v[d]){','if(e.v[d]){hot+=(!d);')
src=src.replace(' init();assert(argc==8);',' init();assert(argc==9); S=atoi(argv[8]);')
src=src.replace('d.run();}','d.run();}')
src=src.rstrip()[:-1]+'''cerr<<states<<","<<terms<<","<<fills<<","<<edges<<","<<hot<<"\\n";}'''
src=src.replace(' R high=profile?', ' lambda=atof(getenv("LAM")); R high=profile?')
w={(r['q'],r['width']):float(r['scaled_weight']) for r in csv.DictReader(open('uniform2754_load_compare_width.csv'))}
def run(z):
    cap,S,lam=z
    with open(sys.argv[1]) as rows:
        ans=subprocess.run([str(exe),'28','11','1','1','48','0',str(cap),str(S)],stdin=rows,env={**os.environ,'LAM':str(lam)},text=True,capture_output=True,check=True)
    lines=list(csv.reader(ans.stdout.splitlines()))
    assert len(lines)==84
    a,b,c=[sum(float(z[i])*w[z[0],z[1]] for z in lines) for i in [8,9,10]]
    row=[cap,S,lam,round(a,7),round(b,7),round(c,7),*(int(x) for x in ans.stderr.strip().split(','))]
    print(*row,flush=True)
    return row
if __name__=='__main__':
 with tempfile.TemporaryDirectory(prefix='Uniform2754ChainCompact') as td:
    exe=Path(td)/'test'
    subprocess.run(['c++','-O3','-march=native','-std=c++17','-x','c++','-','-o',str(exe)],input=src,text=True,check=True)
    test=[(a,b,c) for a in [6,7,8] for b in [5,6,7,8,9,10] if a<=b+1 for c in [1.1664,1.08]]
    if len(sys.argv)>2:test=[tuple(map(float,z.split(','))) for z in sys.argv[2:]]
    with ThreadPoolExecutor(4) as pool:res=list(pool.map(run,test))
    with open('Uniform2754ChainCompact.csv','w') as f:
        wri=csv.writer(f,lineterminator='\n')
        wri.writerow('active,state,lambda,mean,cost,fallback,states,terms,fills,edges,hot'.split(','))
        wri.writerows(res)
