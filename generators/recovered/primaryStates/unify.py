from pathlib import Path
p=Path('Uniform2753Opening.cpp')
s=p.read_text()
needle=' bool reuse = u!=16 && !shared5[n].empty();'
s=s.replace(needle,''' // A handful of pooled lookups needed by the other openings may
 // be absent in the width-16 menu. Include them throughout the suffix.
 if(u==16&&14<=n&&n<=17){
  for(int b=5;b<=10;b++)for(int i=0;i<=1;i++)for(int k=0;k<=1;k++){
   Row extra{i,k,2-k,0,0,0,1,0};
   if(none_of(menu[b].begin(),menu[b].end(),[&](Row w){return key(w)==key(extra);}))
    menu[b].push_back(extra);
  }
 }
'''+needle)
p.write_text(s)
