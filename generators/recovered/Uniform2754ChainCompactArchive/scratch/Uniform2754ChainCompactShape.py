from Uniform2754ChainCompactFront import *
# Use a shared endpoint selected at x=y=h=w=0 as a prototype. The prototype
# may be chosen freely. It is an input, never a trusted exact response.
src=src.replace('int S=0,A=0,T=0;', 'int S=0,A=0,T=0,Stride=0,prec=0;')
src=src.replace('S=atoi(argv[8]);','Stride=atoi(getenv("STRIDE"));prec=atoi(getenv("PREC"));S=atoi(argv[8]);')
src=src.replace('  for(int b=0;b<=65;b++)v[b]+=flat;', '''  for(int b=0;b<=65;b++)v[b]+=flat;
  if(Stride && j>=2 && (x||y||h||w)){
   auto& ref=step(j,k,0,0,0,0);
   for(int b=0;b<66;b+=Stride){
    R ratio=0;
    for(int i=b;i<min(b+Stride,66);i++){
     assert(ref[i]>0 || !v[i]);
     if(ref[i]>0)ratio=max(ratio,v[i]/ref[i]);
    }
    if(prec && ratio>0){
     int ex;R mant=frexp(ratio,&ex);
     ratio=ldexp(ceil(ldexp(mant,prec)),ex-prec);
    }
    for(int i=b;i<min(b+Stride,66);i++)v[i]=ref[i]*ratio;
   }
  }''')
def replay(z):
    S,stride,prec=z
    with open(sys.argv[1]) as rows:
        ans=subprocess.run([str(exe),'28','11','1','1','48','0','8',str(S),'8','4'],stdin=rows,env={**os.environ,'LAM':'1.2321','STRIDE':str(stride),'PREC':str(prec)},text=True,capture_output=True,check=True)
    lines=list(csv.reader(ans.stdout.splitlines()))
    assert len(lines)==84
    a,b,c=[sum(float(z[i])*w[z[0],z[1]] for z in lines) for i in [8,9,10]]
    row=[S,stride,prec,round(a,7),round(b,7),round(c,7),*(int(x) for x in ans.stderr.strip().split(','))]
    print(*row,flush=True)
    return row
if __name__=='__main__':
 with tempfile.TemporaryDirectory(prefix='Uniform2754ChainCompact') as td:
    exe=Path(td)/'test'
    subprocess.run(['c++','-O3','-march=native','-std=c++17','-x','c++','-','-o',str(exe)],input=src,text=True,check=True)
    test=[(b,c,d) for b in [8,9] for c in [0,3,6,11,22,66] for d in ([0,11] if c else [0])]
    with ThreadPoolExecutor(4) as pool:res=list(pool.map(replay,test))
    with open(Path(__file__).with_suffix('.csv'),'w') as f:
        wr=csv.writer(f,lineterminator='\n')
        wr.writerow('state,stride,prec,mean,cost,fallback,states,terms,fills,edges,hot'.split(','))
        wr.writerows(res)
