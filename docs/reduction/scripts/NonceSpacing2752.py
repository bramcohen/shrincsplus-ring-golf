"""Candidate token-spacing savings outside S rewrites. Argument: projection directory."""
from collections import Counter
from pathlib import Path
import re,sys,subprocess,hashlib
s=Path(sys.argv[1])
sizes={m:int(v) for m,v,l in (r.split('\t') for r in (s/'sizes.tsv').read_text().splitlines()[1:]) if l=='src'}
for r in (s/'redirects.tsv').read_text().splitlines()[1:]:
    m,_,_,d=r.split('\t')
    if m in sizes:sizes[m]-=int(d)
base='cae8a714ff12afbe5e04d2c7ca754b8be88a2c0f'
tree={}
for l in subprocess.check_output(['git','ls-tree','-l',base+':src'],text=True).splitlines():
    meta,path=l.split('\t')
    m=path[:-5]
    if not path.endswith('.lean') or m not in sizes or int(meta.split()[3])!=sizes[m]:continue
    short=re.sub('^Uniform275[24]','',m)
    if re.match('FinalP|ProductScalar|RimArithmetic|Ordinary|PairedLow|Outside|Transport|ChainRadius|Alias29Contacts|High|Verif|Load|Alias29Check|ChainRim|Alias29Eval|Alias29Cached|Image',short):continue
    if re.search('Salt|Alias29Blocks|Alias29Sections|Image|Interior|Product|Early34|Exact78|Fresh28|Nonce',m):continue
    tree[m]=meta.split()[2]
counts=Counter()
by=Counter()
digest=hashlib.sha256()
block=re.compile(r'^/-((?:(?!/-|-/).)*?)-/[ \t]*\n',re.S|re.M)
skip=re.compile(r'^\s*(import|open|namespace|end|attribute|#|set_option|syntax|macro|notation|scoped|local|export|section)')
space=re.compile(r'(?<=[\w)\]}])( := | : |, )(?=[\w(])')
def compact(match):
    op=match[0].strip()
    counts[op]+=len(match[0])-len(op)
    return op
def inspect(m,src):
    text=src.decode()
    clean=block.sub('',text)
    if '/-' in clean or '-/' in clean:return
    bounds=[(x.start(),x.end()) for x in block.finditer(text)]
    def rewrite(part):
        return ''.join(line if skip.match(line) or any(c in line for c in ('"','--',chr(96),'«','»'))
                       else space.sub(compact,line) for line in part.splitlines(True))
    out=''
    start=0
    for i,j in bounds:
        out+=rewrite(text[start:i])+text[i:j]
        start=j
    data=(out+rewrite(text[start:])).encode()
    assert data.replace(b' ',b'')==src.replace(b' ',b'')
    if data!=src:
        by[m]=len(src)-len(data)
        digest.update(m.encode()+b'\0'+data+b'\0')
with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as p:
    for m,key in sorted(tree.items()):
        p.stdin.write((key+'\n').encode())
        p.stdin.flush()
        n=int(p.stdout.readline().split()[2])
        src=p.stdout.read(n)
        assert p.stdout.read(1)==b'\n' and n==sizes[m]
        inspect(m,src)
assert sum(by.values())==sum(counts.values())
print(len(tree),sum(sizes[m] for m in tree),len(by),counts,sum(by.values()))
print(digest.hexdigest(),by.most_common(5))
for k in (10,100,250,500):
    print(k,sum(by.values())-sum(v for _,v in by.most_common(k)))
