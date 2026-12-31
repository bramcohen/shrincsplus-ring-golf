"""Rebuild the 32 packed edge blocks by backward ceilings."""
import re
import subprocess


def coeff(d):
    return 12**d*13**(36-d) if d<=31 else 0


def main():
    assert __debug__
    text = subprocess.check_output(["git","show",
        "315d20a4c:src/Uniform2754OutsideTripleEdgeTable.lean"]).decode()
    packed = [int(s) for s in re.findall(r"^  \| \d+ => (\d+)$",text,re.M)]
    assert len(packed)==32
    v = {1024:2**170}
    terms = 0
    denom = 13**36*2048**2
    for b in reversed(range(1024)):
        total = v[1024]*coeff(1024-b)*2048**2
        for i in range(4,10):
            h = 1<<(9-i)
            for x in range((b+h)//(2*h),min(1<<i,(b+31+h)//(2*h))+1):
                nxt = min(1024,(2*x+1)*h)
                assert b<nxt
                terms += 1
                total += 20500*coeff(max(0,(2*x-1)*h-b))*v[nxt]
        v[b] = (total+denom-1)//denom
        assert v[b] < 2**171
        assert v[b] == (packed[b//32]>>(171*(b%32)))%(2**171),(b,v[b],(packed[b//32]>>(171*(b%32)))%(2**171))
    assert packed==[sum(v[32*t+j]<<(171*j) for j in range(32)) for t in range(32)]
    print(len(text.encode()),sum(len(str(p)) for p in packed),terms,v[0],max(v.values()).bit_length())


if __name__=="__main__":
    main()
