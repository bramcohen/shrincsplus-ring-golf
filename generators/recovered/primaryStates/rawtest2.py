from pathlib import Path
import subprocess,sys
a=Path('Uniform2754ChainPrefixProofOpenScan.cpp').read_text()
b=Path('Uniform2754ChainPrefixProofOpenScan.py').read_text()
r=Path('/tmp/primaryStates')
for idx,mode in enumerate(['wideDouble','double','wideHalf']):
 x=0 if mode=='omit' else 4
 c=a.replace('1.L,3.L,4.L,5.L,6.L,12.L,32.L',f'{x}.L')
 if 'loose' in mode:c=c[:c.index('    if(r){')]+ '    p=&P[r];\n'+c[c.index('    auto &o=raw'):]
 if 'wide' in mode:c=c.replace('(m.j==0?1.L:.5L)','1.L')
 c=c.replace('min(1.L,((long double)','min('+('1.5L' if mode=='wideHalf' else '2.L')+',((long double)')
 if mode=='nodisc':c=c.replace('min(prior,1.L/cap)','(1.L/cap)')
 if mode=='skiphalf':c=c.replace('min(prior,1.L/cap)','prior')
 path=str(r/('test'+mode))
 Path(path+'.cpp').write_text(c)
 subprocess.run(['c++','-std=c++17','-O3',path+'.cpp','-o',path],check=True)
 with open(path+'.out','w') as o:subprocess.run([path],stdout=o,check=True)
 py=b.replace('7*28*','1*28*').replace('1,3,4,5,6,12,32',str(x)+',').replace('sum(val(4))','sum(val('+str(x)+'))')
 with open(path+'.csv','w') as o:subprocess.run([sys.executable,'-B','-','/tmp/chainbinsEdge.snj78Zwm',path+'.out'],input=py,text=True,stdout=o,check=True)
 import csv
 rows=list(csv.DictReader(open(path+'.csv')))
 print(mode,sum(float(z['fixedFour']) for z in rows),flush=True)
