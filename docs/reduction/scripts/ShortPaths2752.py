"""Price only residual namespace segments in surviving opens and definitions."""
import subprocess,re,sys,itertools
from collections import Counter,defaultdict
from pathlib import Path
from hashlib import sha256
def residual(m):
    short=re.sub('^Uniform275[24]','',m)
    if re.match('FinalP|ProductScalar|RimArithmetic|Ordinary|PairedLow|Outside|Transport|ChainRadius|Alias29Contacts|High|Verif|Load|Alias29Check|ChainRim|Alias29Eval|Alias29Cached|Image',short):return False
    if re.search('Salt|Alias29Blocks|Alias29Sections|Image|Interior|Product|Early34|Exact78|Fresh28|Nonce',m):return False
    return not re.match('ShrinkTrim|Sign|Uniform2754(Final|.*Ledger|Remaining|Limited|ChainBins|Replay|Certified)',m)
def source(p):
    sizes={m:int(v) for m,v,l in (r.split('\t') for r in (p/'sizes.tsv').read_text().splitlines()[1:]) if l=='src'}
    for r in (p/'redirects.tsv').read_text().splitlines()[1:]:
        m,_,_,d=r.split('\t')
        if m in sizes:sizes[m]-=int(d)
    tree={}
    for l in subprocess.check_output(['git','ls-tree','-l','cae8a714ff:src'],text=True).splitlines():
        meta,path=l.split('\t')
        m=path[:-5]
        if path.endswith('.lean') and m in sizes and int(meta.split()[3])==sizes[m]:
            tree[m]=meta.split()[2]
    with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as cat:
        for m,h in sorted(tree.items()):
            cat.stdin.write((h+'\n').encode());cat.stdin.flush()
            data=cat.stdout.read(int(cat.stdout.readline().split()[2]))
            assert cat.stdout.read(1)==b'\n'
            yield m,data.decode()

assert __debug__
p=Path(sys.argv[1])
assert sha256((p/'sizes.tsv').read_bytes()).hexdigest()=='430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13'
assert sha256((p/'redirects.tsv').read_bytes()).hexdigest()=='b015389242554292d940aec9436f35c6af95b2e8bf09d31a77696f3b0bc5766a'
window=(p/'window780.tsv').read_bytes()
assert sha256(window).hexdigest()=='6a73152d19401fac81cf8dbbd7ab89f7e227bf616146ee553b949c0f8d312359'
data=dict(source(p))
assert sum(map(residual,data))==2565
namespaces=set()
used=set()
words=r'[A-Za-z_][A-Za-z0-9_]*'
clean={}
for m,t in data.items():
    used.update(re.findall(words,t))
    a=re.sub(r'(?s)/-.*?-/|(?m:--[^\n]*)','',t)
    if '/-' in a or '-/' in a:continue
    clean[m]=a
    for ns in re.findall(r'^namespace ([A-Za-z0-9_.]+)\s*$',a,re.M):
        namespaces.update(ns.split('.'))
counts=defaultdict(Counter)
for line in window.decode().splitlines():
    seen=set()
    for m in line.split()[1:]:
        if m not in clean:continue
        group='rest' if residual(m) else 'other'
        for l in clean[m].splitlines():
            if not l.startswith('open ') or not re.fullmatch(r'open [a-zA-Z0-9_ .()]+',l):continue
            if l in seen:continue
            seen.add(l)
            if l.startswith(('open scoped','open only')):continue
            for name in l.split('(',1)[0].split()[1:]:
                if name.split('.')[0] in ['Mathlib','Lean','Std','ShrincsGolf','ShrincsGolfCandidate','Classical','Finset','Set','List']:continue
                for w in name.split('.'):
                    if len(w)>=4 and w in namespaces and w not in {'_root_','Alias29','U2752','Images','ShrincsGolf','ShrincsGolfCandidate'}:counts[group][w]+=1
pool=(a+b for n in (1,2) for a in 'JXQZY' for b in map(''.join,itertools.product('0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ',repeat=n)) if a+b not in used)
rename={k:next(pool) for k in sorted(counts['rest'],key=lambda k:(-counts['rest'][k],k))}
print('keys',len(rename))
for g,c in counts.items():
    print(g,sum((len(k)-len(rename.get(k,k)))*n for k,n in c.items()),c.most_common(15))
body=Counter()
for m,t in clean.items():
    if not residual(m):continue
    live=False
    for l in t.splitlines():
        if l and not l[0].isspace():
            live=bool(re.match(r'^(?:(?:private|protected|noncomputable) )*(?:def|abbrev) ',l))
        if not live:continue
        if l.lstrip().startswith(('open ','namespace ','end ','import ','#','set_option ','variable ','attribute ')):continue
        if any(w in l for w in ('"','«','»','@[')):continue
        for name in re.findall(r"(?<![\w.])(?:[A-Za-z_][\w']*\.)+[A-Za-z_][\w']*",l):
            body.update(w for w in name.split('.')[:-1] if w in rename)
print('body',sum((len(w)-len(rename[w]))*n for w,n in body.items()),body.most_common(10))
ranking=sorted(((counts['rest'][w]+body[w])*(len(w)-len(z)),w,z) for w,z in rename.items())[::-1]
print('top',ranking[:10])
print('prefixes',[(i,sum(x[0] for x in ranking[:i])) for i in (10,20,40,80,len(ranking))])
text=''.join(f'{w} {z} {k}\n' for k,w,z in ranking)
print(sha256(text.encode()).hexdigest())
if len(sys.argv)>2:Path(sys.argv[2]).write_text(text)
