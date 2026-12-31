"""Verify every signer data block using the shared alphabet, the LUT and eight exceptions."""
from hashlib import sha256
import re
import subprocess

assert __debug__


def source(name):
    return subprocess.check_output(["git","show",f"5f12e83796:src/{name}.lean"],text=True)


src = source("SignImage2752")
alphabet = source("Alias29Alphabet")
old = [int(x,16) for x in re.search(r"blocks 8 256 \[([^\]]+)\]",src)[1].split(",")]
assert len(old)==160
payload = bytearray(40960)
for i in range(5265):
    payload[4*i:4*i+4] = (128*(i%39)+79872*(i//39)).to_bytes(4,"little")
offset = 24576
for name,n in zip(("top","second","middle","last","guard"),(510,510,2890,4050,510),strict=True):
    literal = re.search(rf"def {name} : Nat := (0x[0-9a-fA-F]+)",alphabet)[1]
    payload[offset:offset+n] = int(literal,16).to_bytes(n,"little")
    offset += n
assert offset==33046
exceptions = set(range(83,89))|{156,157}
for i in exceptions:
    assert 21060<=256*i and 256*(i+1)<=24576 or 33046<=256*i
    payload[256*i:256*(i+1)] = old[i].to_bytes(256,"little")
assert old==[int.from_bytes(payload[i:i+256],"little") for i in range(0,len(payload),256)]
digest = sha256(payload).hexdigest()
assert "Data SHA-256: "+digest in src
print(sum(len(hex(x))-2 for x in old),sum(len(hex(old[i]))-2 for i in exceptions),digest)
