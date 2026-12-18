from Uniform2754ChainCompactFront import *
src=src.replace('int S=0,A=0,T=0;', 'int S=0,A=0,T=0;R tol=0,grow=0;int prec=0;long long protos=0,flats=0,addresses=0,largest=0,skips=0;')
src=src.replace('S=atoi(argv[8]);','tol=atof(getenv("TOL"));grow=atof(getenv("RATIO"));prec=atoi(getenv("PREC"));S=atoi(argv[8]);')
src=src.replace('cerr<<states', 'cerr<<protos<<","<<flats<<","<<addresses<<","<<largest<<","<<skips<<","<<states')
src=src.replace(' void prepare(){', ''' vector<Bill> book[11][9];
 R up(R x){
    if(x<=0)return 0;
    int ex;R mant=frexp(x,&ex);
    return ldexp(ceil(ldexp(mant,prec)),ex-prec);
 }
 void prepare(){''')
src=src.replace('if(u!=16){','''if(u!=16){
   for(int j=0;j<5;j++)for(int k=0;k<9;k++)book[j][k].clear();''')
src=src.replace('  for(int b=0;b<=65;b++)v[b]+=flat;', '''  for(int b=0;b<=65;b++)v[b]+=flat;
  if(!j||!tol){skips++;return v;}
  R minV=*min_element(v.begin(),v.begin()+66),maxV=*max_element(v.begin(),v.begin()+66);
  R slack=min(0.75,tol*pow(grow,max(0,k+x+y+h+w-3)));
  if(maxV<=minV*(1+slack)){
    flats++;for(int i=0;i<66;i++)v[i]=up(maxV);return v;
  }
  auto &shapes=book[j][k]; R curr=up(minV);
  int index=0;
  for(auto &z:shapes){
   R low=0,high=maxV*(1+slack);
   for(int i=0;i<66&&low<=high;i++){
    if(!z[i]){if(v[i]>curr)high=-1;continue;}
    low=max(low,(v[i]-curr)/z[i]);high=min(high,(v[i]*(1+slack)-curr)/z[i]);
   }
   low=up(low);
   if(low<=high){
    addresses+=1+int(log2(index+1));
    for(int i=0;i<66;i++)v[i]=curr+low*z[i];
    return v;
   }
   index++;
  }
  addresses+=1+int(log2(index+1));largest=max(largest,(long long)index+1);
  Bill z{};R scale=up(maxV-minV);
  for(int i=0;i<66;i++){
    z[i]=up((v[i]-minV)/(maxV-minV));v[i]=curr+scale*z[i];
  }
  shapes.push_back(z);protos++;
  }'''.rstrip()[:-1])
def replay(z):
    S,tol,grow,prec=z
    with open(sys.argv[1]) as rows:
        ans=subprocess.run([str(exe),'28','11','1','1','48','0','8',str(S),'8','4'],stdin=rows,env={**os.environ,'LAM':'1.2321','TOL':str(tol),'RATIO':str(grow),'PREC':str(prec)},text=True,capture_output=True,check=True)
    lines=list(csv.reader(ans.stdout.splitlines()))
    assert len(lines)==84
    a,b,c=[sum(float(z[i])*w[z[0],z[1]] for z in lines) for i in [8,9,10]]
    row=[S,tol,grow,prec,round(a,7),round(b,7),round(c,7),*(int(x) for x in ans.stderr.strip().split(','))]
    print(*row,flush=True)
    return row
if __name__=='__main__':
 with tempfile.TemporaryDirectory(prefix='Uniform2754ChainCompact') as td:
    exe=Path(td)/'test'
    subprocess.run(['c++','-O3','-march=native','-std=c++17','-x','c++','-','-o',str(exe)],input=src,text=True,check=True)
    test=[(s,tol,grow,prec) for s in [8,9] for tol,grow in [(.0015,1.5),(.002,2),(.004,2.5),(.006,2),(.01,1.25)]for prec in [12]]
    with ThreadPoolExecutor(4) as pool:res=list(pool.map(replay,test))
    with open(Path(__file__).with_suffix('.csv'),'w') as f:
        wr=csv.writer(f,lineterminator='\n')
        wr.writerow('state,tol,grow,prec,mean,cost,fallback,protos,flats,addresses,largest,skips,states,terms,fills,edges,hot'.split(','))
        wr.writerows(res)
