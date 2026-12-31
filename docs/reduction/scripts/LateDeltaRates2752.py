"""Losslessly encode compact late rate mantissas by row and exponent differences."""
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from late_direct_rate_layout import key_of, compact, replay, quantized


def rows(deck, pooled):
    size = 15660 if pooled else 39512
    out = [dict() for _ in range(size)]
    for f,d in sorted(deck.items()):
        table = d.pool if pooled else d.fine
        for key,terms in table.items():
            for flag,s,*tags,value in terms:
                i = key_of(f,pooled,key,flag,sum(tags))
                assert s not in out[i] and 0 <= s < 29 and value > 0
                out[i][s] = value
    for row in out:
        if row:
            assert max(row)-min(row)+1 == len(row)
    return out


def code(v,b):
    e = max(0,(v-1).bit_length()-1-b)
    return (e<<b)+((v-1)>>e)+1


def decode(x,b):
    k,m = divmod(x,1<<b)
    return x if k < 2 else ((1<<b)+m) << (k-1)


def encode(row,b,k,offset,order):
    n = len(row)
    if not n:
        return 0,1
    x = 1 + (n<<1) + (min(row)<<6)
    length = 11
    prev = last = 0
    for j,s in enumerate(sorted(row)):
        e,m = divmod(code(row[s],b),1<<b)
        assert 0 <= e < 1024
        prediction = last if order==1 or j<2 else 2*last-prev
        token = e-prediction+offset
        escape = (1<<k)-1
        if j==0:
            x += e << length
            length += 10
        elif 0 <= token < escape:
            x += token << length
            length += k
        else:
            x += (escape+(e<<k)) << length
            length += k+10
        prev,last = last,e
        x += m << length
        length += b
    assert x < 1<<length
    return x,length


def unpack(x,b,k,offset,order):
    pos = 0
    def take(width):
        nonlocal pos
        val = (x>>pos) % (1<<width)
        pos += width
        return val
    out = {}
    if take(1):
        n,first = take(5),take(5)
        prev = last = 0
        for j in range(n):
            if j==0:
                e = take(10)
            else:
                token = take(k)
                prediction = last if order==1 or j<2 else 2*last-prev
                e = take(10) if token==(1<<k)-1 else prediction+token-offset
            prev,last = last,e
            out[first+j] = decode((e<<b)+take(b),b)
    return out,pos


def verify(deck):
    banks = [rows(deck,p) for p in (False,True)]
    assert sum(len(row) for bank in banks for row in bank)==324155
    for b in [11,9,7,5,4]:
        for k,offset,order in [(4,10,1),(3,4,2),(2,2,2)]:
            digest = sha256()
            digits = 0
            maxbits = 0
            for bank in banks:
                for start in range(0,len(bank),64):
                    page = bank[start:start+64]
                    word = length = 0
                    for row in page:
                        x,width = encode(row,b,k,offset,order)
                        word += x << length
                        length += width
                    digits += (length+3)//4
                    maxbits = max(maxbits,length)
                    digest.update(f"{word:0{(length+3)//4}x}\n".encode("ascii"))
                    for row in page:
                        got,width = unpack(word,b,k,offset,order)
                        assert got == {s:quantized(v,b+1) for s,v in row.items()}
                        word >>= width
                        length -= width
                    assert word == length == 0
            print(b,k,offset,order,digits,maxbits,digest.hexdigest(),flush=True)


if __name__ == "__main__":
    verify(compact(replay.R.generate(verify=True)))
