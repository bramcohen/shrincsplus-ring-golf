"""Classify the 16027 source inventory before choosing any isolated measurements."""
from pathlib import Path
from collections import Counter,defaultdict
import hashlib,sys,subprocess,re,json,csv

scope,repo,recovered,generated,builds,logs,out=map(Path,sys.argv[1:])
inputs={n:('written',b) for k,n,b,*r in map(str.split,(scope/'new').read_text().splitlines())}
for kind,n,b,_ in map(str.split,(scope/'signer').read_text().splitlines()):
    if kind!='extra':
        assert n not in inputs
        inputs[n]=('signer',b)
for row,head in zip((scope/'provenance/sources.tsv').read_text().splitlines(),(scope/'provenance/headers').read_text().splitlines(),strict=True):
    n,kind,path=row.split()
    assert n not in inputs
    inputs[n]=(kind if kind in ['generated','recovered-src'] else 'S',json.loads(head)[1])
assert len(inputs)==16027
profiles={}
for line in logs.read_text().splitlines():
    job,m=line.split()
    if m not in inputs:continue
    src=builds/job/(m+'.lean')
    if not src.is_file() or not src.with_suffix('.olean').is_file():continue
    code=src.read_bytes()
    log=src.with_suffix('.log').read_text(errors='replace')
    fields=dict(re.findall(r'(?m)^\s*(elaboration|type checking)\s+([0-9.]+m?s)$',log.split('cumulative profiling times:')[-1]))
    def seconds(key):
        v=fields.get(key,'0s')
        return float(v[:-2])/1000 if v.endswith("ms") else float(v[:-1])
    profiles[m]=code,seconds('elaboration'),seconds('type checking'),job

def classify(code,name):
    text=re.sub(rb'/\-.*?\-/|--[^\n]*',b'',code,flags=re.S)
    text=re.sub(rb'(?m)^import [^\n]+',b'',text)
    n=len(text)
    lit=sum(len(x) for x in re.findall(rb'0x[0-9a-fA-F]+|\d+',text))
    proofs=len(re.findall(rb'(?m)^(?:private )?(?:theorem|lemma|instance|example)\b',text))
    kernel=len(re.findall(rb'\bdecide\s+\+kernel|\bshrincs_block\b|\beval%',text))
    tactic=len(re.findall(rb'\b(?:simp|omega|linarith|nlinarith|norm_num|ring|rw|apply|exact|have|calc|refine|grind|aesop|unfold|cases|rcases|intro|obtain|induction|constructor|congr|ext|split)\b',text))
    if n>=800 and lit*2>=n and not proofs:label='Data'
    elif kernel and (kernel*4>=proofs and kernel*10>=tactic):label='Kernel'
    elif n>=800 and lit*4>=n and tactic<max(10,n//1000):label='Data'
    elif n<=2300 and tactic<10:label='Glue'
    elif tactic>=8 or proofs or kernel:label='Tactic'
    elif lit*10>=n:label='Data'
    else:label='Glue'
    evidence='source'
    if name in profiles:
        src,e,k,j=profiles[name]
        if re.sub(rb'(?m)^set_option profiler[^\n]*\n',b'',src)==code and e>1 and b'debug.skipKernelTC true' not in src:
            label='Kernel' if k>=0.5*e else 'Tactic'
            evidence=j
    return label,n,lit,proofs,kernel,tactic,evidence

counts=Counter()
sizes=Counter()
def digest(raw):return hashlib.sha1(b'blob %d\0'%len(raw)+raw).hexdigest()
with subprocess.Popen(['git','-C',repo,'cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as cat, out.open('x') as f:
    print('module cohort blob bytes class body digitBytes proofs evals tactics evidence sha256',file=f)
    for n,(kind,b) in sorted(inputs.items()):
        if kind in ['written','generated','recovered-src']:
            pref={'written':scope/'src','generated':generated,'recovered-src':recovered}[kind]
            data=(pref/(n+'.lean')).read_bytes()
        else:
            cat.stdin.write((b+'\n').encode());cat.stdin.flush()
            row=cat.stdout.readline().split()
            assert len(row)==3,(n,b)
            data=cat.stdout.read(int(row[2]));assert cat.stdout.read(1)==b'\n'
        assert digest(data)==b,(n,b)
        features=classify(data,n)
        counts[features[0]]+=1
        sizes[features[0]]+=len(data)
        print(n,kind,b,len(data),*features,hashlib.sha256(data).hexdigest(),file=f)
    cat.stdin.close()
print('total',sum(counts.values()),sum(sizes.values()))
for k in sorted(counts):print(k,counts[k],sizes[k],round(sizes[k]*12/sum(sizes.values()),2))
print(hashlib.sha256(out.read_bytes()).hexdigest())
