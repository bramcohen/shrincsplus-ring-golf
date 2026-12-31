"""Regenerate all 42 book witness streams. Optional fresh output directory."""
import itertools
import re
import sys
import subprocess
from pathlib import Path
from hashlib import sha256
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"docs/reduction/scripts"))
import Uniform2754WorkerThreeEarlyWave as wave

def encode(word):
    prev = 0
    tokens = []
    for digit, group in itertools.groupby(f'{word:x}'):
        h, n = int(digit, 16), len(list(group))
        assert 1 <= n <= 32
        d, prev = (h-prev)%16, h
        if d == 1 and n <= 3:
            token = n-1, 2
        elif (d,n) == (6,2):
            token = 3, 4
        elif (d,n) == (1,4):
            token = 7, 4
        elif d == 2:
            token = 11 + 16*(n-1), 9
        else:
            token = 15 + 16*d + 256*(n-1), 13
        tokens.append(token)
    assert len(tokens) <= 401
    code = 1
    for t, width in reversed(tokens):
        code = (code << width) + t
    h = result = 0
    rest = code
    while rest > 1:
        tag = rest%16
        if tag%4 < 3:
            d, n, width = 1, tag%4+1, 2
        elif tag == 3:
            d, n, width = 6, 2, 4
        elif tag == 7:
            d, n, width = 1, 4, 4
        elif tag == 11:
            d, n, width = 2, rest//16%32+1, 9
        else:
            d, n, width = rest//16%16, rest//256%32+1, 13
        h = (h+d)%16
        for _ in range(n):
            result = 16*result+h
        rest >>= width
    assert rest == 1 and result == word
    return code


root=Path(__file__).resolve().parents[1]
if len(sys.argv)==2:
    dest=Path(sys.argv[1])
    dest.mkdir()
for tag,loads in [('InteriorFoldBook',range(4,29)),('LargeFirstBook',range(29,46))]:
    h=sha256()
    size=old=digits=0
    for q in loads:
        f=root/f'Uniform2752{tag}{q}.lean'
        s=subprocess.check_output(['git','show','cee444f0abf4f09f2509f38dac20fcf8d441ef0a:src/'+f.name],cwd=root).decode()
        u,d,rows=wave.book(q)
        assert f'def u : ℕ := {hex(u)}' in s and f'def d : ℕ := {hex(d)}' in s
        xs=s.split('def xs : List (List ℕ × List ℕ) := [')[1].split('\n]')[0]
        seq=re.findall(r'\[([^\]]*)\]',xs)
        assert len(seq)==88
        assert [tuple(int(x,16) for x in a.split(',') if x) for a in seq]==[r for pair in rows for r in pair]
        hs=[v%16 for pair in rows for r in pair for v in r]
        packed=sum(x<<(4*i) for i,x in enumerate(hs))
        digits+=len(hs)
        w=packed
        for t,(left,right) in enumerate(rows,1):
            n=min(2049,wave.reach(wave.cap(q),t),wave.reach(d,t+1))
            v=wave.reach(u,t)
            for high,low,expected in [(n,v,left),(v,max(0,wave.reach(d,t)-q),right)]:
                length=max(0,high-low)
                assert tuple(16*(high-i)+((w>>(4*i))%16) for i in range(length))==expected
                w>>=4*length
        assert w==0
        text='import Uniform2752FirstBookStream\n'+s[:s.index('-- Generated')]+s[s.index('namespace '):s.index('def xs')]
        text+=f'noncomputable def xs := stream {q} cap{max(q,28)} u d (eval% unpackHeights {hex(encode(packed))})'+s[s.index('\n]',s.index('def xs'))+2:]
        text=text.replace('witnessed scans_ok','stream_book scans_ok').replace("witnessed good'","stream_book good'")
        reports=''.join('#print axioms '+name+'\n' for name in re.findall(r'^theorem (\S+)',text,re.M))
        text=text.replace('\nend','\n'+reports+'end',1)
        assert text.count('decide +kernel')==s.count('decide +kernel')
        old+=len(s.encode())
        size+=len(text.encode())
        h.update(f.name.encode()+b'\0'+text.encode()+b'\0')
        if len(sys.argv)==2:
            (dest/f.name).write_text(text)
    print(tag,digits,old,size,h.hexdigest())
