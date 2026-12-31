"""Price declaration spellings and namespace components. Argument: projection directory."""
from collections import Counter
from pathlib import Path
import re,sys,subprocess,hashlib,string,itertools
s=Path(sys.argv[1])
sizes={m:int(v) for m,v,l in (r.split('\t') for r in (s/'sizes.tsv').read_text().splitlines()[1:]) if l=='src'}
for r in (s/'redirects.tsv').read_text().splitlines()[1:]:
    m,_,_,d=r.split('\t')
    if m in sizes:sizes[m]-=int(d)
base='cae8a714ff12afbe5e04d2c7ca754b8be88a2c0f'
tree={}
residual=set()
for l in subprocess.check_output(['git','ls-tree','-l',base+':src'],text=True).splitlines():
    meta,path=l.split('\t')
    m=path[:-5]
    if not path.endswith('.lean') or m not in sizes or int(meta.split()[3])!=sizes[m]:continue
    tree[m]=meta.split()[2]
    short=re.sub('^Uniform275[24]','',m)
    if re.match('FinalP|ProductScalar|RimArithmetic|Ordinary|PairedLow|Outside|Transport|ChainRadius|Alias29Contacts|High|Verif|Load|Alias29Check|ChainRim|Alias29Eval|Alias29Cached|Image',short):continue
    if re.search('Salt|Alias29Blocks|Alias29Sections|Image|Interior|Product|Early34|Exact78|Fresh28|Nonce',m):continue
    if re.match("ShrinkTrim|Sign|Uniform2754(Final|.*Ledger|Remaining|Limited|ChainBins|Replay|Certified)",m):continue
    residual.add(m)
block=re.compile(r'^/-((?:(?!/-|-/).)*?)-/[ \t]*\n',re.S|re.M)
head=re.compile(r"^(?:@\[[^\n]*?\]\s*)?(?:(?:private|noncomputable|protected|local|unsafe|partial) )*(theorem|lemma|def|abbrev|structure|class|inductive) +(?:[\w']+\.)*([A-Za-z][A-Za-z_0-9]{5,})(?![\w'.])")
component=re.compile(r"[\w']+")
decl={}
tokens=set()
ns=Counter()
counts=[Counter() for _ in range(6)]
local={}
reports={}
banned=set()
def inspect(m,src):
    text=block.sub('',src.decode())
    tokens.update(component.findall(text))
    if '/-' in text or '-/' in text:return
    local[m]=Counter()
    reports[m]=set()
    for line in text.splitlines():
        if '"' in line or chr(96) in line or '«' in line:continue
        line=line.split('--')[0].strip()
        if not line or line.startswith('import '):continue
        b=0
        if line.startswith('namespace '):
            ns.update(component.findall(line[10:]))
        if line.startswith(('namespace ','end ','open ','set_option ','attribute ')):b=1
        if line.startswith('#print axioms '):
            b=2
            reports[m].add(line.split()[-1].split('.')[-1])
        match=head.match(line)
        if match:
            k,n=match.groups()
            decl.setdefault(n,[]).append((k,m))

        c=component.findall(line)
        counts[b].update(c)
        if b==0:local[m].update(c)
        if m in residual:counts[b+3].update(c)
        if b==0:
            banned.update(re.findall(r"(?:[(\[{]|\b(?:fun|intro|let|have|obtain) +)([A-Za-z][\w']{5,})\b",line))
with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as p:
    for m,key in sorted(tree.items()):
        p.stdin.write((key+'\n').encode())
        p.stdin.flush()
        n=int(p.stdout.readline().split()[2])
        src=p.stdout.read(n)
        assert p.stdout.read(1)==b'\n' and n==sizes[m]
        inspect(m,src)
print('inventory',len(tree),len(residual))
alphabet=string.ascii_letters+string.digits
def fresh():
    for length in (2,3,4):
        for chars in itertools.product(alphabet,repeat=length-1):
            alias='z'+''.join(chars)
            if alias not in tokens:yield alias
def price(scope,i):
    rows=[]
    for n,v in decl.items():
        if len(v)!=1 or n in ns or n in banned:continue
        kind,m=v[0]
        if m not in scope or n in ('submission','candidate','certificate','images2752'):continue
        refs=counts[i][n]
        if not refs:continue
        same=local[m][n]
        prints=int(n in reports[m])
        rows.append((min(12,refs)+prints,n,m,kind,refs,same,prints))
    result=[]
    for (hits,n,m,k,r,a,p),short in zip(sorted(rows,reverse=True),fresh(),strict=False):
        result.append((m,n,k,short,r,a,p,hits))
    assert len(result)==len(rows)
    tot=Counter()
    for m,n,k,short,r,a,p,hits in result:
        d=len(n)-len(short)
        for tag,mult in [('full',r+p),('cap',hits),('head',1),('print',p),('local',min(a,12)-1),('away',min(12,r)-min(12,a)),(k,hits)]:
            tot[tag]+=mult*d
    print(len(rows),tot)
    print(hashlib.sha256(''.join(str(row)+'\n' for row in result).encode()).hexdigest())
    print('in-file',tot['head']+tot['local']+tot['print'])
price(set(tree),0)
price(residual,3)
