"""Export candidate page inputs. Lean checks all nonzero contributions independently.
Run with the NativeBadges scratch directory followed by the loads. The last column
is the cutoff for the following full step and is ignored by the terminal page.
"""
import csv,sys,subprocess,tempfile
from pathlib import Path
from Uniform2754ChainOrderedProofNativeBadges import combined
from Uniform2754ChainOrderedProofNativeFine import weight

def source(base,root):
    c=combined(base,root)
    def remove(text,start,end):
        a=text.index(start)
        return text[:a]+text[text.index(end,a):]
    c=remove(c,'   for(auto [key,mass]:hold){','  wildEnd=true;')
    c=c.replace('  wildEnd=true;','  }\n  wildEnd=true;')
    c=remove(c,'     if(j>=8)for(int lag','    }}')
    c=remove(c,'  if(j==10) {','  swap(A,B);')
    c=c.replace('tables();refresh();','tables();')
    c=c.replace('  R skipped=0;',r"""
  for(int e=0;e<2;e++)for(int k=0;k<=q;k++)for(int r=0;r<=q-k;r++)
    if(lost[e][k][r][0]>0)cout<<u<<','<<q<<','<<j<<','<<e<<','<<k<<','<<r<<",0,0,0,other,0,"<<lost[e][k][r][0]<<"\n";
  R skipped=0;""")
    c=c.replace('if(cut<=q-k)lost',r"""
     cout<<u<<','<<q<<','<<j<<','<<e<<','<<k<<','<<x<<','<<y<<','<<z<<','<<tag<<",kept,"<<cut<<","<<v<<'\n';
     if(cut<=q-k)lost""")
    return c

def main():
    base=Path(sys.argv[1]).resolve()
    selected=set(map(int,sys.argv[2:])) or {3}
    jobs=[]
    for row in csv.DictReader(Path('Uniform2754ChainOrderedProofNativeMix.csv').open()):
        n,u,t=map(int,(row['n'],row['width'],row['cap']))
        if n in selected:
            jobs.append(f"{(16,32,64).index(u)} {n} {t/float(weight(u,n))} {len(jobs)} 1\n")
    assert len(jobs)==3*len(selected)
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)
        exe=root/'scan'
        subprocess.run(['c++','-O3','-std=c++17','-I',str(base),'-x','c++','-','-o',str(exe)],input=source(base,root),text=True,check=True)
        print('width,q,b,i,k,x,y,z,tag,kind,cut,mass',flush=True)
        subprocess.run([str(exe)],input=''.join(jobs),text=True,cwd=base,check=True)
if __name__=='__main__':main()

