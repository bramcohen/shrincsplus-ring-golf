from pathlib import Path
import sys,subprocess
path=Path(sys.argv[1]);path.mkdir(exist_ok=True)
src=Path('pack_high_prep.py').read_text()
part=Path('pair_second_partial.py').read_text()
ns={};exec(part.split('src=src.replace(" (path')[0],ns)
src=src.replace("p=Path('pair_second_prefix.py').read_text()", "p=partial")
src=src.replace('s=s.replace(\'void tables()', """s=s.replace("Z[5][4][2][2]","Z[5][4][2][4]").replace("out<2;out++){\\n  if(mask&","out<4;out++){\\n  if(mask&")
s=s.replace('void tables()""")
exec(src,dict(partial=ns['src']))
s=Path('pack_high.cpp').read_text()
s=s.replace('R eps=1e-57L','R eps=1e-48L')
s=s.replace('R cost[4][31][11][Q]', 'R cost[4][4][31][11][Q]')
s=s.replace('void charge(int q,int lag,','void charge(int q,int end,int lag,').replace('cost[lag][k]', 'cost[lag][end][k]').replace('charge(q,0,k+1','charge(q,0,0,k+1')
s=s.replace('unordered_map<int,R> post[4];','unordered_map<int,R> post[4][4];')
s=s.replace('     R *p=Z[block][lag][e][0]+pos;', '''     if(!j)continue;
     for(int end=0;end<=lag;end++){
     R *p=Z[block][lag][e][end]+pos;''').replace('else post[lag][code(i,k+r+1-i,x,z,tag)]+=val;','else post[lag][end][code(i,k+r+1-i,x,z,tag)]+=val;\n      }')
s=s.replace('for(auto [key,mass]:post[lag])','for(int end=0;end<=lag;end++)for(auto [key,mass]:post[lag][end])').replace('charge(q,lag,k,','charge(q,end,lag,k,')
s=s.replace('if(t<2||t>26)continue;', 'if(t<5||t>26)continue;for(int end=0;end<=lag;end++)').replace('<<k<<" 0 "<<m;', '<<k<<" "<<end<<" "<<m;')
(path/'partial.cpp').write_text(s)
subprocess.run(['clang++','-std=c++17','-O3','partial.cpp','-o','run'],cwd=path,check=True)
subprocess.run(['clang++','-std=c++17','-O3','pack_high_top.cpp','-o',path/'top'],check=True)
