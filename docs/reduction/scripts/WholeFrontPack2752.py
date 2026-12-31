"""Round-trip literal data for the retained-front reference closure. No Lean execution."""
import ast
from collections import Counter
from hashlib import sha256
import re
import subprocess as sp

base='3ebc9588313a461fe839d02c28a575bafeb3e74a'
prefix='Uniform2752InteriorBandSieve'
ls=sp.check_output(['git','ls-tree','-r',base,'src/'],text=True)
oids={l.split()[3][4:-5]:l.split()[2] for l in ls.splitlines() if l.endswith('.lean')}
cat=sp.Popen(['git','cat-file','--batch'],stdin=sp.PIPE,stdout=sp.PIPE)
def source(m):
    cat.stdin.write((oids[m]+'\n').encode())
    cat.stdin.flush()
    b=cat.stdout.read(int(cat.stdout.readline().split()[2]))
    assert cat.stdout.read(1)==b'\n'
    return b.decode()

def trees(line):
    # Only accept the generator's four constructor forms and the literal key lists.
    tok=re.findall(r'kn|kb|kl|an|al|\d+|[^\s]',line)
    i=0
    def next_token(want=None):
        nonlocal i
        t=tok[i]
        i+=1
        assert want is None or t==want,(want,t)
        return t
    def number():
        return int(next_token())
    def seq(read):
        next_token('[')
        xs=[]
        while tok[i]!=']':
            if xs:next_token(',')
            xs.append(read())
        next_token(']')
        return xs
    def leaf():
        next_token('kl')
        return seq(number),seq(number),number(),number(),number()
    def sub():
        next_token('(')
        v=tree()
        next_token(')')
        return v
    def tree():
        t=next_token()
        if t=='kb':return 0,seq(leaf)
        if t=='al':return 0,number(),number()
        if t=='an':return 1,number(),sub(),sub()
        assert t=='kn'
        next_token('(')
        c=number()
        for a in ('*','10','^'):next_token(a)
        d=number()
        next_token(')')
        return 1,c,d,sub(),sub()
    v=tree()
    assert i==len(tok)
    return v

# Separate local profile dictionary. No cross-import of the column proofs.
profiles=[]
indexes={}
for i in range(6):
    for s in re.findall(r'\(\d+, \d+, \d+, \[[\d, ]*\]\)',source(prefix+'SetsData'+str(i))):
        x=ast.literal_eval(s)
        if str(x) not in indexes:
            indexes[str(x)]=len(profiles)
            profiles.append(x)
assert len(profiles)==3101
print('profile dictionary raw list',len(str(profiles)))
coeff=[]
fees=[]
for i in range(17):
    for a,b,c in re.findall(r'kl \[[0-9,]*\] (\[[0-9,]*\]) (\d+) (\d+)',source(prefix+'ColData'+str(i))):
        pair=(ast.literal_eval(a),int(b))
        if pair not in coeff:coeff.append(pair)
        if int(c) not in fees:fees.append(int(c))
assert len(coeff)==32 and len(fees)==17
def translate(tag,v,back):
    if tag=='p':
        return [[(a,profiles[b] if back else indexes[str(b)]) for a,b in row] for row in v]
    if tag=='k':
        if v[0]:return 1,v[1],v[2],translate(tag,v[3],back),translate(tag,v[4],back)
        if back:return 0,[(x,*coeff[y],fees[z],g) for x,y,z,g in v[1]]
        return 0,[(x,coeff.index((y,c)),fees.index(z),g) for x,y,c,z,g in v[1]]
    return v

# A list has schema [length width, item schema]. Tuples concatenate fields.
schemas={'b':[8,(6,2,[8,(8,[5,(5,'v')])])],
         's':[16,[3,7]],'p':[6,[12,([3,7],12)]],
         'k':'K','a':'A'}
def branch(kind,t):
    if kind=='K':return (42,5,'K','K') if t else ([5,([3,7],5,5,14)],)
    assert kind=='A'
    return (14,'A','A') if t else (14,31)

def encode(sc,x,out):
    if isinstance(sc,int):
        assert type(x)==int and 0<=x<1<<sc,(sc,x)
        out.append((sc,x))
    elif type(sc)==list:
        assert type(x)==list
        encode(sc[0],len(x),out)
        for v in x:encode(sc[1],v,out)
    elif type(sc)==tuple:
        assert type(x)==tuple
        for a,b in zip(sc,x,strict=True):encode(a,b,out)
    elif sc=='v':
        w=x.bit_length()
        encode(8,w,out)
        encode(w,x,out)
    else:
        encode(1,x[0],out)
        encode(branch(sc,x[0]),x[1:],out)

def decode(sc,get):
    if type(sc)==int:return get(sc)
    if type(sc)==list:return [decode(sc[1],get) for _ in range(get(sc[0]))]
    if type(sc)==tuple:return tuple(decode(t,get) for t in sc)
    if sc=='v':return get(get(8))
    tag=get(1)
    return (tag,)+decode(branch(sc,tag),get)

W=4096
def roundtrip(tag,value):
    fields=[]
    encode(schemas[tag],translate(tag,value,False),fields)
    words=[]
    acc=used=0
    for w,x in fields:
        acc+=x<<used
        used+=w
        if used>=W:
            words.append(acc%2**W)
            used-=W
            acc>>=W
    if used:words.append(acc)
    literal='F.'+tag+' ['+','.join(map(str,words))+']'
    nums=ast.literal_eval(literal[4:])
    pos=0
    def get(w):
        nonlocal pos
        j,i=divmod(pos,W)
        pos+=w
        if not w:return 0
        v=nums[j]>>i
        if i+w>W:v+=nums[j+1]<<(W-i)
        return v%2**w
    assert translate(tag,decode(schemas[tag],get),True)==value
    assert pos==sum(w for w,x in fields)
    return literal,len(fields),len(words)

assert __debug__
stats={}
digest=sha256()
digest.update(repr((profiles,coeff,fees)).encode())
for suffix in ['ShortData']+[f'{part}Data{i}' for part,n in [('Sets',6),('Bins',34),('Col',17)] for i in range(n)]:
    name=prefix+suffix
    s=source(name)
    group=re.sub('[0-9]+$','',suffix)
    cnt=stats.setdefault(group,Counter())
    cnt['original']+=len(s.encode())
    edits=[]
    if group=='ColData':
        for match in re.finditer(r'(?m)^  ((?:kn|kb|an|al) .+)$',s):
            l=match[1]
            if re.search(r'\([KW]\d+c',l):continue
            edits.append((*match.span(1),l[0],trees(l)))
    else:
        for match in re.finditer(r'(?ms)^noncomputable def (sl\d+|L\d+|rows) : [^\n]+? := (\[.*?\])\n\n',s):
            edits.append((*match.span(2),{'s':'s','L':'p','r':'b'}[match[1][0]],ast.literal_eval(match[2])))
    assert edits,name
    for a,b,t,v in reversed(edits):
        literal,n,k=roundtrip(t,v)
        s=s[:a]+literal+s[b:]
        cnt.update(fields=n,words=k,edits=1)
    cnt['new']+=len(s.encode())
    digest.update((name+' '+sha256(s.encode()).hexdigest()+'\n').encode())
cat.stdin.close()
assert cat.wait()==0
for g,v in stats.items():print(g,v)
print('total',sum(stats.values(),Counter()),digest.hexdigest())
