from pathlib import Path
import re
f=Path('Uniform2753JointReplay.cpp')
s=f.read_text()
s=s.replace('// Independent exact integer pricing under the threshold-4 policy, for loads 9-28.', '''// Integer diagnostic for loads 7 through 28. Run with ROOT 28 MENU... .
// Default uses the eight-date docket. --legacy-pad reproduces the first
// joint replay with 12 units of padding. --pair uses separate dates 32 and
// 33, and --coarse-flag runs the same pair with the earlier premium rule.''')
s=re.sub(r'#ifdef SHARE_FIVE.*?#endif\n','',s,flags=re.S)
s=re.sub(r'using Shape=.*?static Z rate','static Z rate',s,flags=re.S)
s=re.sub(r'static Z pool.*?static int hi;', 'static int hi;\nstatic bool paired=false, coarse=false;\nstatic int padding=8;',s,flags=re.S)
s=s.replace('Map pages[12];\nbool joint=false;\nint target;\n','').replace('int high=min(rec,o+', 'int high=min(rec,(coarse?int(a>0):o)+')
s=s.replace('void price(){\n\n Map combined;', 'void emit(const Map& combined,int label,int scale){\n'+s[s.index('  Z scalar=0;'):s.index(' for(auto& a:menu)')].replace('power(16*rad[5],n+1);','power(16*rad[5],n+1)*scale;').replace('<<8<<','<<label<<')+'}\nvoid price(){\n assert(7<=n && n<=hi && (u==16||u==32||u==64));\n Map combined;')
s=s.replace('date<=39','date<=(paired?33:39)').replace('  if(b==9)', '''  if(paired){
   for(int k=7;k>=0;k--)col=step(k,col,0);
   emit(col,date,65536);
   continue;
  }
  if(b==9)''')
s=s[:s.index(' for(int b=7;b>=0;b--)combined')]+''' if(!paired){
  for(int b=7;b>=0;b--)combined=step(b,combined,padding);
  emit(combined,8,1);
 }
'''+s[s.index(' for(auto& a:menu)'):]
s=s[:s.index(' if(argc>1')] + ''' if(argc>1 && string(argv[1]).find("--")==0){
  string mode=argv[1];
  coarse=mode=="--coarse-flag";
  paired=coarse||mode=="--pair";
  if(mode=="--legacy-pad")padding=12;
  else assert(paired);
  argc--;argv++;
 }
 assert(argc>3);
 ifstream vs(string(argv[1])+(paired?"/factors.in":"/joint.in"));
 assert(vs);
 int nq,nu,nd;
 while(vs>>nq>>nu>>nd){
  assert(7<=nq && nq<=28 && (nu==16||nu==32||nu==64) && nd>=1 && nd<=(paired?2:8));
  for(int d=0;d<=nq;d++){vs>>V[nq][nu][nd][d];assert(vs&&V[nq][nu][nd][d]>0);}
 }
 assert(vs.eof());hi=atoi(argv[2]);assert(7<=hi&&hi<=28);
 '''+s[s.index('populate(argv[1]'):]
f.write_text(s)
