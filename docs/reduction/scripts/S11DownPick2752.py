"""Check duplicated source fragments modulo signer parameters."""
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
def part(n,d,ranges):
    assert n not in removed
    lines=read(n+'.lean',d).splitlines()
    s='\n'.join(l for a,b in ranges for l in lines[a-1:b])
    return re.sub(r'\s+',' ',re.sub(r'/-.*?-/|--[^\n]*','',s,flags=re.S)).strip()
down='SignLogA5SignDown2752'
pick='SignLogA5SignPick2752'
a=part(down,'97cd8bf37c398a48c04143ddfea03be841f0eb905b56629cb17f71fbe463324d',[(29,48),(52,165)])
b=part('Top2752ScanDown','ef281eeabf0611ad78c3f91210b49a0eec8b02e2751ce3465b2c83f390555751',[(53,72),(180,293)])
c=part(pick,'e6977d104fb298865a8d3bbda2ca7555516bcc43c1dfd522d511527e60c044d1',[(26,136)])
d=part('Top2752ScanRootPick','0780d21714ec0fbce0bf8487071ac4929406dd3ee103c5b0d32131715fe40b1b',[(150,163),(238,241),(259,350)])
def norm(s):
    for old,new in [('SignDownAt','DownAt'),('SignRootAt','RootAt'),('signNext','next'),
                    ('sign_',''),('0x1010','0x1020'),('0x5808','0x1148'),
                    ('restricted','Keygen.Image2752.image'),('liveBlocks.batch','TopBatch.keygen_batch')]:
        s=s.replace(old,new)
    return s
for name,s,t,reserve in [(down,a,b,1250),(pick,c,d,850)]:
    assert norm(s)==t,name
    debit=sum(int(l[5]) for l in map(str.split,local.splitlines()) if l[1]==name)
    raw=re.sub(r"\w+'?",lambda m:'' if m[0] in labels else m[0],s)
    gross=len(raw.replace(' ','').encode())
    print(name,gross,debit,reserve,gross-debit-reserve)
