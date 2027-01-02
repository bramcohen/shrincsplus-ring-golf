"""Inventory the presence bits needed for least-price late frames on RT-14b."""
from collections import Counter
import re
import subprocess

PIN = '23bac364036feb0ddd7edc2f722462835f25f7e6'


def decode(s):
    def nat(word):
        value = 0
        for ch in word:
            c = ord(ch)
            assert 35 <= c <= 126 and c not in (44, 45, 92)
            value = value*89 + c - (35 if c < 44 else 37 if c < 92 else 38)
        return value
    x, *tail = s.split(',')
    value = nat(x)
    assert len(tail) % 2 == 0
    for shift, chunk in zip(tail[::2],tail[1::2]):
        value = (value << (4*nat(shift))) + nat(chunk)
    return value


def fields(expr, count, width):
    words = [decode(s) if s else int(z,16) for s,z in re.findall(r'"([^"]*)"|(0x[0-9a-f]+)',expr)]
    assert len(words) == (count+255)//256, (len(words), count, expr[:40])
    assert all(x.bit_length() <= 256*width for x in words)
    return [(words[t//256] >> (width*(t%256))) % (1<<width) for t in range(count)]


def bits(data, pair):
    if pair:
        return [bool((word >> j) % 2**19) for word in data for j in (0,19)]
    return list(map(bool,data))


def inspect(n, catalog):
    text = subprocess.check_output(['git','show',f'{PIN}:src/LateDirectFrames{n}.lean']).decode()
    constants = {name:decode(s) for name,s in re.findall(r'private def (d\d+) : Nat := eval% Z "([^"]*)"',text)}
    counts = Counter()
    for line in text.splitlines():
        line = re.sub(r'(?<==> )d(\d+)\b',lambda m:hex(constants[m[0]]),line)
        if ': Frame := ⟨' in line:
            head, body, pool = line.split('⟨')[1].split(',(fun ')
            h = constants[head] if head in constants else decode(head.split('"')[1])
            assert h.bit_length() <= 36*29
            total = 0
            for g in range(29):
                length = (h >> (36*g+12)) % 4096
                if length:
                    assert (h >> (36*g+24)) % 4096 == total
                    total += length
            assert total <= 8192
            fine = bits(fields(body,total,38), True)
            high = bits(fields(pool,2*(n+1),19), False)
            catalog.add((h,tuple(fine)))
            counts.update(frames=1, head_bits=36*29, fine_bits=len(fine),
                          fine=sum(fine), pool_bits=len(high), pool=sum(high))
        if re.match(r'def u(?:8|9|10) ',line):
            data = [decode(s) if s else int(z,16)
                    for s,z in re.findall(r'"([^"]*)"|(0x[0-9a-f]+)',line)]
            assert len(data)==4
            counts.update(date_bits=4*9, scan=2*(n+1)*(n+2))
        if ': Charges := ⟨' in line:
            size, body, pool = line.split('⟨')[1].split(',(fun ')
            size = int(size)
            assert size < 4096
            fine = bits(fields(body,2*size,19), False)
            high = fields(pool,(n+1)*(n+2),19)
            counts.update(bills=1, size_bits=12, detail_bits=len(fine),
                          detail=sum(fine), base=len(high))
    assert counts['frames']==12 and counts['bills']==3
    return counts


def rate_shapes():
    text = subprocess.check_output(['git','show',PIN+':src/LateDirectTables.lean']).decode()
    for part,count in zip(text.split('heads j :=')[1:],(8*(29+5*286)+16*1740,9*4*435),strict=True):
        head,body = part.split('body j :=')
        headers = fields(head,count,28)
        spans = sorted((h>>10,h & 31) for h in headers if h & 31)
        end = 0
        for start,length in spans:
            assert start==end and length <= 29
            end += length
        assert end < 2**18
        data = fields(body,end,21)
        print('heads, active, body digits', count,len(spans),len(data))


if __name__ == '__main__':
    rate_shapes()
    catalog = set()
    totals = sum((inspect(n,catalog) for n in range(7,29)),Counter())
    print(totals)
    print('unique layouts',len(catalog))
    width = (len(catalog)-1).bit_length()
    small = sum(36*29+len(mask) for _,mask in catalog) + totals['frames']*width
    small += totals['pool_bits'] + totals['size_bits'] + totals['detail_bits'] + totals['date_bits']
    print('dictionary bits, characters',small,(small+5)//6)
    b = sum(v for k,v in totals.items() if k.endswith('_bits'))
    print('bits, safe six-bit characters',b,(b+5)//6)
