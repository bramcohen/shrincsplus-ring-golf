from pathlib import Path
import csv,subprocess,sys,os,tempfile,hashlib
from concurrent.futures import ThreadPoolExecutor
src=Path('uniform2754_chain.cpp').read_text()
print('sha',hashlib.sha256(src.encode()).hexdigest(),flush=True)
src=src.replace('struct DP {','''long long states=0, terms=0, fills=0, edges=0, hot=0; int S=0,A=0,T=0;
struct DP {
 R rad[11][29][29]{};
''')
src=src.replace('   for(int h=0;h<=q-k;h++){','''   for(int m=0;m<=q-k;m++)rad[j][k][m]=z[m];
   for(int h=0;h<=q-k;h++){''')
src=src.replace('int s=shape(j),len=min(4,s);\n  R r=', '''if(k+x+y+h+w>S||k>A){v.fill(tail[j][k]*pow(lambda,x+y+h)*pow(sqrt(lambda),w));return v;}
  states++;
  int s=shape(j),len=min(4,s);
  R r=''')
src=src.replace('   int z=l?', '''   // If all continuations for the current active subset are assigned the scalar tail,
   // do not enumerate duration bins or different arrival roles. Charge the largest raw
   // multiplier to every recent occurrence, retaining the selection polynomial.
   if(k+t+l>A||k+t+x+y+h>S||t+l>T){
     R big=rad[j][k][t+l]*p*pow(lambda,x+y)*pow(sqrt(lambda),h-l)*(spike?4:1)*(second?1+nonzeroSlot:1);
     flat+=big;v[66]+=big;continue;
   }
   terms++;
   int z=l?''')
src=src.replace('auto fill=[&](int role, Bill&g,int t,int l){','''auto fill=[&](int role, Bill&g,int t,int l){fills++;''')
src=src.replace('auto &dst=step','''edges++;
    auto &dst=step''')
src=src.replace('if(e.v[d]){','if(e.v[d]){hot+=(!d);')
src=src.replace(' init();assert(argc==8);',' init();assert(argc==11); S=atoi(argv[8]); A=atoi(argv[9]);T=atoi(argv[10]);')
src=src.rstrip()[:-1]+'''cerr<<states<<","<<terms<<","<<fills<<","<<edges<<","<<hot<<"\\n";}'''
src=src.replace(' R high=profile?', ' lambda=atof(getenv("LAM")); R high=profile?')
w={(r['q'],r['width']):float(r['scaled_weight']) for r in csv.DictReader(open('uniform2754_load_compare_width.csv'))}
def run(z):
    A,S,T,lam=z
    with open(sys.argv[1]) as rows:
        ans=subprocess.run([str(exe),'28','11','1','1','48','0','8',str(S),str(A),str(T)],stdin=rows,env={**os.environ,'LAM':str(lam)},text=True,capture_output=True,check=True)
    lines=list(csv.reader(ans.stdout.splitlines()))
    assert len(lines)==84
    a,b,c=[sum(float(z[i])*w[z[0],z[1]] for z in lines) for i in [8,9,10]]
    row=[A,S,T,lam,round(a,7),round(b,7),round(c,7),*(int(x) for x in ans.stderr.strip().split(','))]
    print(*row,flush=True)
    return row
if __name__=='__main__':
 with tempfile.TemporaryDirectory(prefix='Uniform2754ChainCompact') as td:
    exe=Path(td)/'test'
    subprocess.run(['c++','-O3','-march=native','-std=c++17','-x','c++','-','-o',str(exe)],input=src,text=True,check=True)
    test=[(a,b,c,d) for a,b,c in [(7,8,4),(8,8,4),(8,8,5),(8,9,4)] for d in [1.2,1.24,1.29,1.34]]
    if len(sys.argv)>2:test=[tuple(map(float,z.split(','))) for z in sys.argv[2:]]
    with ThreadPoolExecutor(4) as pool:res=list(pool.map(run,test))
    with open(Path(__file__).with_suffix('.csv'),'w') as f:
        wr=csv.writer(f,lineterminator='\n')
        wr.writerow('active,state,arrivals,lambda,mean,cost,fallback,states,terms,fills,edges,hot'.split(','))
        wr.writerows(res)
