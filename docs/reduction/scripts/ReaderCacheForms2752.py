"""Rebuild the complete 315d20a4c cache trees and validity proofs from upstream equalities."""
from hashlib import sha256
import re
import subprocess

assert __debug__
root = "315d20a4c:src/"
target = subprocess.check_output(["git","show",root+"Alias29CachedRows.lean"],text=True)
modules = re.findall(r"^import (Alias29M?Eval\d+)$",target,re.M)
assert len(modules) == 142
blobs = subprocess.check_output(["git","cat-file","--batch"],
    input="".join(root+m+".lean\n" for m in modules).encode())
offset = 0
leaves = []
value_size = 0
for module in modules:
    start = blobs.index(b"\n",offset)+1
    size = int(blobs[offset:start].split()[2])
    src = blobs[start:start+size].decode()
    offset = start+size+1
    theorem = module[7:].lower()
    assert f"theorem {theorem} : " in src
    mark = theorem.startswith("m")
    lhs = "markValue" if mark else "code"
    pattern = lhs + r" ((?:\d+ ){5}\d+)" + (" base" if mark else "") + r" = \((-?0x[0-9a-f]+):Int\)"
    cases = re.findall(pattern,src)
    assert cases and len(cases) == src.count(lhs+" ")
    for i,(args,val) in enumerate(cases):
        key = int(mark)
        for a,radix in zip(map(int,args.split()),(11,5,5,7,7,7),strict=True):
            assert a < radix
            key = key*radix+a
        value_size += len(val)
        path = theorem + ".2"*i + (".1" if i+1<len(cases) else "")
        entry = f"(.entry ⟨{str(mark).lower()},{args.replace(' ',',')}⟩ ({val}:Int))"
        proof = f"({'fromMark' if mark else 'fromGrid'} {args} {path})"
        leaves.append((key,entry,proof))
assert offset == len(blobs)
leaves.sort()
assert len(leaves) == len({k for k,_,_ in leaves}) == 978


def tree(items):
    if len(items)==1:
        return items[0]
    m = len(items)//2
    first,left,hl = tree(items[:m])
    cut,right,hr = tree(items[m:])
    return first,f"(.fork {cut} {left}\n {right})",f"(branch {cut} {hl} {hr})"


def emit(name,proof,items):
    key,body,term = tree(items)
    text = f"def {name} : Cache := {body}\ntheorem {proof} : {name}.valid := {term}\n"
    return (key,name,proof),text


tables = []
rebuilt = ""
for i in range(0,len(leaves),24):
    node,text = emit(f"tab{i}",f"tab{i}ok",leaves[i:i+24])
    tables.append(node)
    rebuilt += text
rebuilt += emit("known","validRows",tables)[1]
old = target[target.index("def tab0 :"):target.index("theorem readRows")]
assert old == rebuilt, next((i,old[i:i+70],rebuilt[i:i+70]) for i in range(min(len(old),len(rebuilt))) if old[i]!=rebuilt[i])
length = len(old.encode())
print(len(tables),length,value_size,length-value_size,sha256(old.encode()).hexdigest())
