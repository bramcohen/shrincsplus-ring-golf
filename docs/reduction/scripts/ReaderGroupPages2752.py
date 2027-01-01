"""Rebuild both threshold trees and round-trip the profile and group pages."""
from collections import Counter
from ast import literal_eval
from itertools import combinations
from hashlib import sha256
import re,subprocess
blob='9212fc3f050587e29b58b02c4acb4c56f3ea11ed'
text=subprocess.check_output(['git','cat-file','blob',blob]).decode()
ps,gs=[l.strip() for l in text.splitlines() if len(l)>1000]
profiles=[tuple(map(int,[a,b,c,*d.split(', ')])) for a,b,c,d in re.findall(r'\((\d+), (\d+), (\d+), \[([\d, ]+)\]\)',ps)]
groups=[(int(a),tuple(map(int,b.split(', ')))) for a,b in re.findall(r'\((\d+), \[([\d, ]+)\]\)',gs)]

def tree(values,start,stop,render):
    if stop-start==1:
        return render(values[start])
    k=(start+stop)//2
    return f'if n < {k} then '+tree(values,start,k,render)+' else '+tree(values,k,stop,render)

def chunks(values):
    return [values[i:i+64] for i in range(0,len(values),64)]

def original(data,fmt):
    blocks=chunks(data)
    return tree(blocks,0,len(blocks),lambda a:'['+', '.join(map(fmt,a))+']')

assert original(profiles,lambda a:'('+', '.join(map(str,a[:-5]))+', '+str(list(a[-5:]))+')')==ps
assert original(groups,lambda a:str((a[0],list(a[1]))))==gs
assert len(profiles)==3100 and len(groups)==15582

def pack(xs,b):
    assert all(0<=x<1<<b for x in xs)
    return sum(x<<(b*i) for i,x in enumerate(xs))

def field(z,b,i):
    return (z>>(b*i))&((1<<b)-1)

def encode(a):
    k,b,e,v,w,x,y,z=a
    assert v==16*b
    value=0
    for t,width in [(z,12),(y,12),(x,12),(w,11),(e,2),(b,6),(k-2,2)]:
        assert 0<=t<1<<width
        value=(value<<width)+t
    return value

prof=[pack(list(map(encode,page)),57) for page in chunks(profiles)]
def unpack(i):
    v=field(prof[i//64],57,i%64)
    b=(v>>2)&63
    return (2+(v&3),b,(v>>8)&3,16*b,(v>>10)&2047,
            (v>>21)&4095,(v>>33)&4095,(v>>45)&4095)
assert [unpack(i) for i in range(3100)]==profiles

pages=[]
for page in chunks(groups[3100:]):
    fields=[]
    ends=[0]
    for _,xs in page:
        fields.extend(xs)
        ends.append(len(fields))
    pages.append(pack(ends,12)+(pack(fields,12)<<(65*12)))
def recover(i):
    if i<3100:
        return (0,(i,))
    page,pos=divmod(i-3100,64)
    z=pages[page]
    start,stop=field(z,12,pos),field(z,12,pos+1)
    k=1+(i>=11815)+(i>=15124)+(i>=15555)
    return k,tuple(field(z,12,65+j) for j in range(start,stop))
assert [recover(i) for i in range(15582)]==groups

for seq,orig in [(prof,ps),(pages,gs)]:
    base=1 if seq is prof else 50
    tagged=[(word<<12)+base+i for i,word in enumerate(seq)]
    assert [v>>12 for v in tagged]==seq
    expr=tree(tagged,0,len(seq),hex)
    print(len(seq),max(len(hex(x)) for x in seq),len(orig),len(expr),len(orig)-len(expr),sha256(expr.encode()).hexdigest())
print(sum(len(xs) for _,xs in groups),sum(len(xs) for _,xs in groups[3100:]),
      max(len(xs) for _,xs in groups))
def source(s):
    name=f'3ebc95883:src/Uniform2752InteriorBandSieve{s}.lean'
    return subprocess.check_output(['git','show',name]).decode()
arcs=literal_eval(source('Chains').split('def arcsL : List Arc :=')[1].strip().splitlines()[0])
keys={}
for i in range(17):
    for col,body in re.findall(r'def K(\d+)c\w+ : KT CKey Profile :=\s*([^\n]+)',source(f'ColData{i}')):
        for p,t,g in re.findall(r'kl (\[[\d, ]*\]) (\[[\d, ]*\]) \d+ \d+ (\d+)',body):
            key=col,tuple(literal_eval(p)),tuple(literal_eval(t))
            assert key not in keys
            keys[key]=int(g)
assert len(keys)==84457 and len(set(keys.values()))==15582
visits=Counter()
for col,path,ages in keys:
    if ages:
        continue
    erase=[j for j in path if arcs[j][0]>0 and arcs[j][1]<128 and arcs[j][2]>=3]
    for k in range(1+len(erase)):
        for rm in combinations(erase,k):
            label=col,tuple(j for j in path if j not in rm),tuple(sorted(arcs[j][2] for j in rm))
            visits[label]+=1
print(len(visits),sum(visits.values()))
assert set(visits)==set(keys)
print(sum(len(groups[g][1]) for g in keys.values()),
      sum(visits[label]*len(groups[g][1]) for label,g in keys.items()))
