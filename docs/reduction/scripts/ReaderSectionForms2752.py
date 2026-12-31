"""Reconstruct the sectionAt theorem regions from the imported PC declarations."""
from hashlib import sha256
import re
import subprocess

assert __debug__


def source(name):
    return subprocess.check_output(["git","show",f"315d20a4c:src/Alias29{name}.lean"],text=True)


images = source("Images")
sections = source("Sections")
words = {k:int(v,16) for k,v in re.findall(r"^def (CODE_\w+) : Nat := (0x\w+)$",sections,re.M)}
used = set()
total = labels = count = 0
digest = sha256()
for image in ("Keygen","Sign","Verify"):
    s = images.split(f"namespace {image}\n")[1].split(f"end {image}\n")[0]
    n,v = re.search(r"^def code := unpack 32 (\d+) (0x\w+)$",s,re.M).groups()
    size,word = int(n),int(v,16)
    pcs = sorted((int(pc,16),label) for label,pc in
                 re.findall(r"^abbrev PC_(CODE_\w+) : BitVec 64 := (0x\w+)#64$",s,re.M))
    assert pcs[0][0]==4096 and 4096+4*size<1<<64
    body = ""
    low = image.lower()
    for j,(pc,label) in enumerate(pcs):
        end = pcs[j+1][0] if j+1<len(pcs) else 4096+4*size
        assert pc%4==end%4==0 and pc<end
        offset,length = (pc-4096)//4,(end-pc)//4
        assert (word>>(32*offset))%(1<<(32*length))==words[label]
        used.add(label)
        body += f"theorem {low}_{label}_at : CodeAt {image}.image {image}.PC_{label} (unpack 32 {length} {label}) :=\n"
        body += f"  sectionAt {image}.image {image}.PC_{label} packed{image} {size} {offset} {length} {label}\n"
        body += f"    {low}Code rfl (by decide) (by decide) (by decide +kernel)\n"
        labels += len(label)+1
    assert body in sections, next((x for x in body.splitlines() if x not in sections),image)
    count += len(pcs)
    total += len(body.encode())
    digest.update(body.encode())
    print(image,len(pcs),len(body.encode()))
assert used==set(words) and count==sections.count("  sectionAt ")
print(count,len(used),total,labels,digest.hexdigest())
