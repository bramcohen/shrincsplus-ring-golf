"""Check duplicated source fragments in the heap transfer family."""
from pathlib import Path
from hashlib import sha256
import sys
import re

assert __debug__
p=Path(sys.argv[1])
def read(n,d):
    data=(p/n).read_bytes()
    assert sha256(data).hexdigest()==d
    return data.decode()
labels={l.split()[2] for l in read('names.tsv','327ca0f3daa4748a103daec05655318653712703dabecf403faaf94c6268e50d').splitlines() if l.startswith('label ')}
local=read('locals.tsv','d95b807fc847eb5679da3a467a8d625f99127898b3d3cf55a29721880de48305')
removed=set()
for file,d in [('terminal','923ba86ba9394f26957c3773fd09bfa01d680a3fd5483eca8314f0ad3b43ede1'),
               ('residual','d0696fd5f37de8b0187e37a05fff3e1d1fe2f034619fbce99885f6bfb15a0b98')]:
    removed.update(l.split()[2] for l in read(file+'.tsv',d).splitlines() if l.startswith('candidate'))
removed.update(read('skip.txt','bf92a6154f692ac2b734ef1837b478ba2ad20928ccd06ea884ac9198e0c07c13').split())
tip='SignLogHeapRuleTip2752'
match='SignLogHeapRuleMatch2752'
assert not {tip,match}&removed
def decls(n,d):
    src=read(n+'.lean',d)
    src=re.sub(r'/-.*?-/|--[^\n]*','',src,flags=re.S)
    return {s.split()[1].split('.')[-1]:s for s in re.split(r'(?m)(?=^theorem )',src)
            if s.startswith('theorem '+('TipAt.' if n==tip else 'MatchAt.'))}
a=decls(tip,'ef5f35e8dbc88170c89ff0e22ca2a9b4aff75c064b9980c94d7355510c159373')
b=decls(match,'5045af0b9cbe996f9b609365cb9d920413421c27b68f49467b6b999f028e0c4f')
def norm(s):
    for x,y in [('TipAt.','MatchAt.'),('TipAt l I H s','MatchAt l I H s li ri'),
                ('TipExit l s t v','Stored s t v'),('lk lab tw','m tw'),
                ('st.keep z','st.keepAway z'),('have deep := a.two','have deep := a.deep')]:
        s=s.replace(x,y)
    return ''.join(s.split())
total=0
for k in 'slotN keepAway keepAt searchMemory frame_keep first_word static word24 finish_active finish_other source_keep rec_keep chains rec_keep0 rec_plain rec_twin transfer'.split():
    s=a[k].split('#print')[0]
    if k!='transfer':
        assert norm(s)==norm(b[k].split('#print')[0]),k
    else:
        s=s.split(':= by',1)[1]
    assert 'CodeAt.of_take' not in s
    raw=re.sub(r"\w+'?",lambda m:'' if m[0] in labels else m[0],s)
    n=len(''.join(raw.split()).encode())
    print(k,n)
    total+=n
debit=sum(int(l[5]) for l in map(str.split,local.splitlines()) if l[1]==tip)
print(total,debit,total-debit-24-5500)
