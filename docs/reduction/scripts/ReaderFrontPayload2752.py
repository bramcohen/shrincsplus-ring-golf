"""Round-trip the sparse certificates and regenerate all mainTab literals."""
from ast import literal_eval
from hashlib import sha256
import base64
import re
import subprocess

assert __debug__
rates = (30,31,32,33,34,35,36,37,38,40,41,43,45,46,50,52,53,63,65,66)
columns = [c for c in range(21) if c not in (8,15,16)]


def indices(i):
    if i == 29:
        return [161]
    if i == 28:
        return [147+c for c in (20,19,18,17,14,9,7,1,0)]
    return [21*h+c for h in range(7,min(i,7)-1,-1) for c in reversed(columns)
            if not (i == 0 and h >= 2 and c == 2)]


def encode(pairs):
    buf = bytearray()
    for _,v in pairs:
        n = (v.bit_length()+7)//8
        assert 1 <= n <= 27
        buf.append(n)
        buf.extend(v.to_bytes(n, "little"))
    while len(buf) % 4:
        buf.append(0)
    return base64.b85encode(buf)


def decode(blob, shape):
    buf = base64.b85decode(blob)
    pos = 0
    out = []
    for key in shape:
        n = buf[pos]
        pos += 1
        assert 1 <= n <= 27 and pos+n <= len(buf)
        out.append((key,int.from_bytes(buf[pos:pos+n], "little")))
        pos += n
    assert 0 <= len(buf)-pos <= 3 and not any(buf[pos:])
    return out


for kind, tag in (("Main","lit"),("Extra","litE")):
    digest = sha256()
    entries = rows = before = after = largest = tables = 0
    for r in rates:
        path = f"3ebc95883:src/Uniform2752RetainedFront{kind}R{r}.lean"
        text = subprocess.check_output(["git","show",path],text=True)
        definition = text.split("def "+tag+" :")[1].split("\n\n")[0]
        before += len(definition.encode())
        assert definition.endswith("  | _ => []")
        arms = re.findall(r"^  \| (\d+) => (\[.*\])$",definition,re.M)
        assert [int(i) for i,_ in arms] == (list(range(30)) if kind == "Main" else columns)
        sums = [0]*168
        for k, body in arms:
            pairs = literal_eval(body)
            blob = encode(pairs)
            shape = indices(int(k)) if kind == "Main" else list(reversed(range(8)))
            restored = decode(blob, shape)
            assert restored == pairs
            assert len(set(shape)) == len(shape)
            for j,v in restored:
                sums[j] += v
            rows += 1
            entries += len(pairs)
            after += len(blob)
            largest = max(largest,len(blob))
            digest.update(blob+b"\n")
        if kind == "Main":
            table = text.split("def mainTab :")[1].split("\n\n")[0]
            tables += len(table.encode())
            assert literal_eval(table.split(" := ")[1]) == sums
    print(kind, rows, entries, before, after, largest, tables, digest.hexdigest())
