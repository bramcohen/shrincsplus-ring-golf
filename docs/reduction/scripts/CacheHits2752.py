from collections import Counter
import re
import subprocess
ref='4154bdc7908684cec784815e6ff61b2a8e670e0d'
def text(rev):
    return subprocess.check_output(['git','show',rev+':src/Alias29CachedRows.lean'],text=True)
keys=[]
for mark,fields in re.findall(r'\.entry ⟨(true|false),([0-9,]+)⟩',text(ref)):
    b,s,m,k,a,c=map(int,fields.split(','))
    keys.append(94325*(mark=='true')+8575*b+1715*s+343*m+49*k+7*a+c)
assert len(keys)==978 and keys==sorted(set(keys))
def inner(xs):
    if len(xs)==1:
        return xs[0]
    m=len(xs)//2
    return xs[m],inner(xs[:m]),inner(xs[m:])
body=text('228a314def3f75e5450d9309f94208e4b0ba7dad').split('def known : Cache := ')[1].split('theorem validRows')[0]
tokens=iter(re.findall(r'(?:\.fork |tab)\d+',body))
def parse():
    token=next(tokens)
    if token.startswith('tab'):
        j=int(token[3:])
        return inner(keys[j:j+24])
    return int(token[6:]),parse(),parse()
tree=parse()
assert next(tokens,None) is None
def depth(k):
    x,d=tree,0
    while isinstance(x,tuple):
        p,l,r=x
        x=l if k<p else r
        d+=1
    assert x==k
    return d
print(sorted(Counter(map(depth,keys)).items()))
