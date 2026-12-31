"""Check the rate representation or regenerate the three groups of Lean literals."""
from pathlib import Path
from hashlib import sha256
import re
import subprocess
import sys

base = 'a72f311e5781555a1a3be640f6c89888ef103ed7'
path = Path('src/Uniform2752RetainedArithmetic.lean')
old = subprocess.check_output(['git','show',base+':'+str(path)]).decode()
current = path.read_text()
start = 'def front0 : ℕ'
readers = current[current.index('private def readHeaders'):current.index(start)]
s = old[old.index(start):]
sizes = []


def front(m):
    x = int(m[2],16)
    code = pos = 0
    for i in range(7):
        v = (x >> (225*i)) % 2**225
        if not v:
            pos += 1
        elif v % 2**192 == 0:
            code += (1+4*(v >> 192)) << pos
            pos += 35
        else:
            code += (3+4*v) << pos
            pos += 227
    sizes.append(pos)
    word = code
    result = 0
    for i in range(7):
        if word%2:
            lo = 192 if word%4 == 1 else 0
            word,v = divmod(word//4,2**(225-lo))
            result += v << (225*i+lo)
        else:
            word //= 2
    assert result == x and not word
    return m[1]+f'eval% readFront {code:#x}'


s = re.sub(r'(def front\d+ : ℕ := )(0x\w+)',front,s)
assert len(sizes)==59 and sum(sizes)==55369
raw = re.search(r'⟨dated, (0x\w+),',s)[1]
headers = int(raw,16)
code = pos = 0
fields = [(0,16)]+[(16+10*j,10) for j in range(9)]
for i in range(612):
    for off,w in fields:
        x = (headers >> (106*i+off)) % 2**w
        prev = (headers >> (106*(i-2)+off)) % 2**w if i >= 2 else 0
        if prev != x:
            code += (1+2*x) << pos
            pos += w
        pos += 1
assert pos == 31820
result = 0
word = code
for i in range(612):
    for off,w in fields:
        word,new = divmod(word,2)
        if new:
            word,v = divmod(word,2**w)
        else:
            v = (result >> (106*(i-2)+off)) % 2**w if i >= 2 else 0
        result += v << (106*i+off)
assert result == headers and not word
s = s.replace('⟨dated, '+raw+',',f'⟨dated, (eval% readHeaders {code:#x}),')


def rate(m):
    refs = m[2].split(',')
    bank = list(dict.fromkeys(refs))
    schedule = [0,0,1,1,2,3,4,5]+[6,5]*3+[6,7]*4+[6,8]*3+[9,10]*20
    assert len(bank)==11 and len(refs)==68 and refs == [bank[i] for i in schedule]
    return f'def rates{m[1]} (j : Nat) (b : Bool) : Raw :=\n  rateAt entries{m[1]} [{",".join(bank)}] j b'


s,n = re.subn(r'def rates(\d+) .*?\[([front0-9,]+)\]\.getD i 0⟩',rate,s,flags=re.S)
assert n == 9
updated = old[:old.index(start)]+readers+s
print(len(updated.encode()),sha256(updated.encode()).hexdigest())
if sys.argv[1:] == ['--write']:
    path.write_text(updated)
else:
    assert updated == current
