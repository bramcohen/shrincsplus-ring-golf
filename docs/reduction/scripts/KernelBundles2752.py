"""Build isolated matched probes from exact source bodies on the pinned base."""
import re,sys,hashlib,runpy
from pathlib import Path
from functools import cache

plan="""K1 Alias29Check08C Alias29Check08D Alias29Check08E
K2 Uniform2752InteriorBandSieveColData0 Uniform2752InteriorBandSieveColData1 Uniform2752InteriorBandSieveColData3
K3 Uniform2752InteriorBandSievePieces0
K4 Uniform2752RetainedFrontMainR30 Uniform2752RetainedFrontExtraR30
K5 Uniform2752RetainedFrontMenusCheck0 Uniform2752RetainedFrontMenusCheck1
K6 Uniform2752InteriorBandSieveSetsData0
T1 SignLogCapPotential2752
T2 SignOfferZeroDraw SignOfferZeroRow SignOfferZeroCalls SignOfferZero
T3 Uniform2752InteriorBandSieveTree Uniform2752InteriorBandSieveChunk Uniform2752InteriorBandSieveBound
T4 Alias29IntegerDigits Alias29IntegerCap Alias29BroadGuard
T5 SignLogRefusal2752 SignLogRefusalRetry2752
D1 Uniform2752RetainedFrontMenus
G1 Alias29IntegerStep Alias29IntegerRun Alias29IntegerAdjusted Alias29SizeTest"""
queries=dict(K1="Alias29.Integer.Alias29Check08.B8",K2="Uniform2752InteriorBandSieveColData.ok1c5",
             K3="Uniform2752InteriorBandSieveColData.pk42",K4="Uniform2752RetainedFrontExtraR30.HRef_le",
             K5="Uniform2752RetainedFrontMenus.gok121",K6="Uniform2752InteriorBandSieveSetsData.il37",
             T3="Uniform2752InteriorBandSieveBound.extra_le",D1="Uniform2752RetainedFrontMenus.grpOK_spec",
             G1="Alias29.Integer.singleSafe")
api=runpy.run_path("tools/build.py")
roots=api['EXTERNAL_ROOTS']
header=api['header_imports']
@cache
def get(m):
    return Path('src',m.replace('.','/')+'.lean').read_text()
@cache
def deps(m):
    if m.partition('.')[0] in roots:return ()
    return tuple(header(get(m)))

def bundle(tag,names):
    imports={}
    seen=set()
    parts=[]
    for m in names:
        text=get(m)
        pattern=r"(?m)^import +(\S+)[ \t]*\n"
        assert tuple(re.findall(pattern,text))==deps(m),m
        for d in deps(m):
            if d in names:assert d in seen,(m,d)
            else:imports[d]=None
        parts.append("section\n"+re.sub(pattern,"",text).rstrip("\n")+"\nend\n")
        seen.add(m)
    todo=list(imports)
    external=set()
    while todo:
        m=todo.pop()
        if m in external:continue
        assert m not in names,(tag,m)
        external.add(m)
        todo.extend(deps(m))
    top=''.join("import "+m+"\n" for m in imports)
    body=''.join(parts)
    if tag in queries:
        body+="#print axioms "+queries[tag]+"\n"
    assert "#print axioms " in body
    return top,body,len(external)

if __name__=="__main__":
    mode=sys.argv[1]
    assert mode in ("--plan","--write","--check")
    members=set()
    for line in plan.splitlines():
        tag,*names=line.split()
        assert 1<=len(names)<=40 and not members.intersection(names)
        members.update(names)
        top,body,count=bundle(tag,names)
        print(tag,len(names),count,len(body.encode()),body.count("#print axioms"),hashlib.sha256(body.encode()).hexdigest())
        for arm in ("Plain","Ktc"):
            name="Strata"+arm+tag
            path=Path("src",name+".lean")
            intro="-- measurement only, never merge: "+name+" cee444f0a\n"
            option="set_option debug.skipKernelTC true\n" if arm=="Ktc" else ""
            payload=(top+intro+option+body).encode()
            if mode=="--write":
                with path.open("xb") as f:f.write(payload)
            if mode!="--plan":assert path.read_bytes()==payload
    print("modules",len(members))
