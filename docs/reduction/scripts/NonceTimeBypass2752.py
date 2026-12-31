"""Screen 19 bypass candidates against the measured residual and Walk paths."""
import runpy,sys,re,subprocess
from pathlib import Path
from collections import defaultdict
import hashlib
script=Path(sys.argv.pop(4))
assert hashlib.sha256(script.read_bytes()).hexdigest()=="2f2ea6a025a92d4d92ff1aa71a26f95668ab248c39ee9b18d49ffd23eaae5ac3"
D=runpy.run_path(str(script))
g,fixed,order,rows=[D[k] for k in "g fixed order rows".split()]
assert len(g)==12054
print("post-split edges",sum(map(len,g.values())))
assert all(D["position"][m]>D["position"][d] for m in g for d in g[m])
old={l.split()[3][4:-5].replace('/','.'):l.split()[2] for l in
    subprocess.check_output(['git','ls-tree','-r','cae8a714ff','src/'],text=True).splitlines() if l.endswith('.lean')}
recent=D['obj']
lookup={m:(old if m in fixed else recent).get(m) for m in g}
def stat(x):
    return round(sum(max(float(rows[m]['cpu'])-5.76,0) for m in x if rows[m]['cpu']!='-'),2),len(x),sum(rows[m]['cpu']=='-' for m in x),sum(int(rows[m]['size']) for m in x)
parts={
    "Outside":"OwnerMark Unified FivePins ExceptionSynthetic ExceptionSkip ExceptionRight ExceptionAny Finish ExceptionTagged DepleteLocal LoadBandSynthetic ExceptionUnion ExceptionLoad",
    "Ranks":"Ask Split",
    "Final":"TopOffsetAPinned5713 TopOffsetAPinned WitnessOffsetAPinnedTrue DiagColumn"}
prefix={"Outside":"Uniform2754OutsideTriple","Ranks":"Uniform2754ChainRadiusProof","Final":"Uniform2752FinalP"}
groups={k:{prefix[k]+x for x in v.split()} for k,v in parts.items()}
drop=set.union(*groups.values())
assert len(drop)==19 and drop <= g.keys()
incoming=defaultdict(set)
for m in order:
    for d in g[m]:
        incoming[m]|=incoming[d]
        if d in drop:incoming[m].add(d)
texts={}
public={}
with subprocess.Popen(["git","cat-file","--batch"],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
    def source(h):
        proc.stdin.write((h+"\n").encode())
        proc.stdin.flush()
        t=proc.stdout.read(int(proc.stdout.readline().split()[2]))
        assert proc.stdout.read(1)==b"\n"
        return t.decode()
    for m in sorted(g):
        if m in drop or incoming[m]:
            if not lookup[m]:
                raise ValueError(m)
            else:
                texts[m]=source(lookup[m])
                if m in rows and len(texts[m].encode())!=int(rows[m]["size"]):
                    print("changed",m)
                    if m in recent and recent[m]!=lookup[m]:texts[m]+="\n"+source(recent[m])
    proc.stdin.close()
print("checked",len(texts),"sources")
for m in sorted(drop):
    t=texts[m]
    public[m]=set(re.findall(r"(?m)^(?:private )?(?:theorem|def|abbrev|lemma) ([\w']+)",t))
    assert public[m]
    assert len(t.encode())==int(rows[m]['size'])
    tokens=set(re.findall(r"(?m)^(\S+)",re.sub(r"(?s)/-.*?-/|--[^\n]*","",t)))
    assert not tokens-set("theorem def lemma abbrev private import open namespace end noncomputable section #print variable set_option".split()),(m,tokens)
    for line in t.splitlines():
        if line.startswith("private "):assert line.startswith("private theorem ")
        if line.startswith("#print "):assert line.startswith("#print axioms ")
for m,t in texts.items():
    tokens=set(re.findall(r"[\w']+",t))
    hits={d:sorted(public[d]&tokens) for d in incoming[m] if public[d]&tokens}
    assert not hits or m in drop,(m,hits)
for k,x in groups.items():print(k,stat(x),sum(len(public[m]) for m in x))
print("total",stat(drop))

for k,x in list(groups.items())+[("all",drop)]:
    bypass={}
    changes={}
    for m in order:
        pred=set().union(*(bypass[d] for d in g[m]))
        bypass[m]=pred if m in x else {m}
        if m not in x and pred!=g[m]:
            changes[m]=pred-g[m]
    added=sum(len(("import "+d+"\n").encode()) for ds in changes.values() for d in ds)
    print(k,"clients",len(changes),"added",added,sorted(changes))
    for m in x:
        assert not any(public[m]&set(re.findall(r"[\w']+",texts[c])) for c in drop-x if m in incoming[c])
for k,x in groups.items():
    timed=[rows[m] for m in x if rows[m]['cpu']!='-']
    print(k,"coordinate",round(sum(max(0,float(r['user'])-3)+max(0,float(r['sys'])-6.4) for r in timed),2))
