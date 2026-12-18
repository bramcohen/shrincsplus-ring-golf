"""Second-moment terminal comparisons conditioned on 0..3 forced helpers."""
from flare import *
import os
here=Path(__file__).resolve().parent
os.chdir(here.parent/'bottom')
# Reuse the checked-in inclusion/exclusion model and adjust the guard table.
src=Path('shapes.py').read_text().split('def main():')[0]
src=src.replace('else 12','else cap2').replace('v=(4*y+h)%W','v=2*m+h%2 if private else (4*y+h)%W').replace('z=(4*y+(h^1))%W','z=2*m+(h^1)%2 if private else (4*y+(h^1))%W')
src=src.replace("range(W) if kind", "sorted((j*pow(4,-1,W))%W for j in range(-3,4)) if kind")
model={}
exec(src,model)
os.chdir(here)
orig=model['words']
@cache
def trial(k,g):
 model.update(cap2=g[1],private=k==1,words=orig if g[-1]==-1 else labels(*g))
 table=model['pair_events']('flare' if k==2 else 'merged')
 val=lambda q,c:model['prob'](table,q,c,W)/1020
 if g[-1]!=-1:assert val(1,1)==F(single(*g),255*1020**2),(k,g,val(1,1))
 return [val(20,c) for c in range(4)]
def run():
 base=trial(0,(9,12,19,-1))
 data=json.loads(Path('flare.json').read_text())
 best=[max((r for r in data if r['k']==k),key=lambda r:r['score']) for k in range(3)]
 cases=['AAC','8/15-7/13','8/14-7/13','8/15-8/14','8/13-7/12']
 ref=next(r for r in data if r['name']=='AAC')['mid']
 print('k middle guard verify slack | q20_terminal_ratio_c0..3 | conditional_combined_bits_c1..3')
 for k in range(3):
  for r in data:
   if r['k']!=k or r['name'] not in cases:continue
   g=tuple(r['guard'])
   a=trial(k,g)
   z=[log2(float(x/y)) for x,y in zip(base,a)]
   print(k,r['name'],g,r['verify'],r['slack'],'|',*[round(2**-v,5) for v in z],'|',*[round(z[c]+2*(r['mid'][c-1]-ref[c-1]),4) for c in range(1,4)],flush=True)
if __name__=='__main__':run()
