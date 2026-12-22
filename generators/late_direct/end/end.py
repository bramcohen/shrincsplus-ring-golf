"""Assemble FastEnd certificates from exact integer coefficients."""
from pathlib import Path
import re
from Uniform2754ChainOrderedProofNativeTerminal import slots, signed, tail, second, full
from Uniform2754ChainOrderedProofNativeExtra import buildT, back, results
from Uniform2754ChainOrderedProofNativeChart import header, generate, footer

def body(n):
 f=Path('Alias29'+n+'.lean')
 s=f.read_text()
 return 'section\n'+re.sub('^import .*\n','',s,flags=re.M)+'\nend\n'
def tree(items):
 if len(items)==1:return items[0][1]
 n=len(items)//2
 return '(.fork %d %s\n%s)'%(items[n][0],tree(items[:n]),tree(items[n:]))
def line(a,b,c,v):
 return ((a*32+b)*32+c,f'(.put {a} {b} {c} ({hex(v)}))')
def unit(label,data,fn,imports,dep):
 name='PinAll'+label
 src=''.join(f'import Alias29{x}\n'for x in imports)+'''namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 600000000
'''+f'def memo{label} : Memo := '+tree(data)+f'''
theorem pass{label} : memo{label}.test ({fn})=true := by decide +kernel
end Alias29.FastEnd
'''
 Path('Alias29'+name+'.lean').write_text(src)

def pair(items,kind='memo'):
 if len(items)==1:return items[0][1],items[0][2]
 n=len(items)//2
 a,u=pair(items[:n],kind); b,v=pair(items[n:],kind)
 return f'(.fork {items[n][0]} {a} {b})',f'(mergeMemo _ _ _ {u} {v})' if kind=='memo' else f'⟨{u},{v}⟩'
def custom(name,imp,s,lim=7400000):
 p=''.join('import Alias29PinAll'+a+'\n'for a in imp)+'''namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 700000000
'''+s+'\nend Alias29.FastEnd\n'
 Path(f'Alias29PinAll{name}.lean').write_text(p)

def tail_bank():
 a,u=pair([(d*1024,'memoTail'+str(d),'passTail'+str(d)) for d in range(9)])
 custom('TailBank',['Swap']+['Tail'+str(d)for d in range(9)],f'''def tails : Memo := {a}
def tailFn := tails.use (stageT (memoSigns.use signF))
theorem tailPass : tails.test (stageT (memoSigns.use signF))=true := {u}''')
seq=[(k,j)for k in range(29)for j in range(29-k)]
def bank(i):
 fst=seq.index((i,0))//3
 lst=seq.index((i,28-i))//3
 keys=[f'End{x:03}'for x in range(fst,lst+1)]
 a,u=pair([((k*29+j)*5,'bank'+key,'ok'+key)for key,(k,j) in zip(keys,seq[3*fst::3])],'book')
 name=f'LayerBank{i:02}'
 custom(name,['TailBank']+keys,f'''def row{i} : Book := {a}
theorem rowOk{i} : row{i}.valid := {u}''')
 return name
def make(i):
 name=bank(i)
 for z in range(5):
  key=f'Back{i:02}z{z}'
  data=[line(z,i,l,second(z,i,l))for l in range(29-i)]
  unit(key,data,f'stageB row{i} tailFn',['PinAll'+name],['C29'+name])
def merge_back():
 for i in range(29):
  ns=[f'Back{i:02}z{z}'for z in range(5)]
  s=''
  for z,key in enumerate(ns):
   s+=f'''theorem universal{i}x{z} (L : Book) (ok : L.valid) :
    memo{key}.test (stageB L tailFn)=true := by
  rw [backSwap L row{i} ok rowOk{i}]
  exact pass{key}
'''
  custom(f'AllBack{i:02}',ns,s)

def run(n,deps,items):
 p=Path('Alias29'+n+'.lean')
 s=''.join('import Alias29'+a+'\n' for a in dict.fromkeys(deps))+''.join(body('PinAll'+a)for a in items)
 p.write_text(s)

def main():
 unit('Signs',[line(n,d,0,signed(n,d)) for n in range(29) for d in range(9)],'signF',['PinAllMemo'],[])
 for d in range(9):
  unit('Tail'+str(d),[line(d,i,l,tail(d,i,l))for i in range(29)for l in range(29-i)],'stageT (memoSigns.use signF)',['PinAllSigns'],[])
 tail_bank()
 for n in range(0,len(seq),3):
  key=f'End{n//3:03d}'
  items=[]
  for k,j in seq[n:n+3]:
   for d in range(5):
    digits=slots(k,j,d)
    z=1+sum(digits)
    v=sum(x*z**i for i,x in enumerate(digits))
    items.append(((k*29+j)*5+d,f'(.line {k} {j} {d} {hex(z)} {hex(v)})'))
  txt='''import Alias29PinAllVerify
namespace Alias29.FastEnd
set_option maxRecDepth 32000
set_option maxHeartbeats 800000000
def bank'''+key+' : Book := '+tree(items)+'\ntheorem ok'+key+' : Book.valid bank'+key+' := Book.passes _ (by decide +kernel)\nend Alias29.FastEnd\n'
  Path('Alias29PinAll'+key+'.lean').write_text(txt)
 for i in range(29):make(i)
 merge_back()
 run('EndTools',['PinAllBank','PinAllMemo'],['Verify','Swap','Signs'])
 run('EndTails',['EndTools'],['Tail'+str(i)for i in range(9)]+['TailBank'])
 for i in range(0,145,3):
  ns=['End%03d'%j for j in range(i,min(145,i+3))]
  run('EndBundle%02d'%(i//3),['EndTools'],ns)
 for k in range(29):
  j='%02d'%k
  deps=['EndBundle%02d'%(int(a)//3) for a in re.findall(r'import Alias29PinAllEnd(\d+)',Path('Alias29'+'PinAllLayerBank'+j+'.lean').read_text())]
  run('EndWide'+j,['EndTails']+deps,['LayerBank'+j]+['Back'+j+'z'+str(z) for z in range(5)]+['AllBack'+j])

 for k in range(29):
  for h in range(0,29-k,5):
   key=f'Out8x{k}x{h}'
   rows=[line(k,j,0,full(k,j))for j in range(h,min(29-k,h+5))]
   unit(key,rows,'stageF book8 previous',['PinAllMergedBack'],[])
   run(f'EndResult{k}x{h}',['EndRoot'],[key])
 buildT()
 for k in range(0,30,3):back(k,k+3)
 results()
 Path('Uniform2754ChainOrderedProofNativeChart41.lean').write_text(
     'import Uniform2754ChainOrderedProofNativeEager\n'+header+generate(41)+footer)

if __name__=='__main__':main()
