"""Packed row descriptors, archive keys and scalar fields."""
def key(j,k,x,y,h,w,q=8,u=16):
    return (q<<35)+(u//16<<30)+(j<<25)+(k<<20)+(x<<15)+(y<<10)+(h<<5)+w
def layout(words):
    """Pack one triangular page with byte-aligned, column-specific widths."""
    assert words and all(0<=w<2**2080 for w in words)
    offsets=[0]
    for i in range(13):
        peak=max((w>>(160*i)) % 2**160 for w in words)
        offsets.append(offsets[-1]+(peak.bit_length()+7)//8)
    assert 0<offsets[-1]<256
    packed=bytearray()
    for w in words:
        for i in range(13):
            val=(w>>(160*i)) % 2**160
            packed.extend(val.to_bytes(offsets[i+1]-offsets[i],'little'))
    for j,w in enumerate(words):
        restored=0
        for i in range(13):
            base=j*offsets[-1]
            restored+=int.from_bytes(packed[base+offsets[i]:base+offsets[i+1]],'little')<<(160*i)
        assert restored==w
    return bytes(offsets),bytes(packed)

def hx(n):return f'0x{n:x}'
def fold(xs,w):
 assert all(x.bit_length()<=w for x in xs)
 return sum(x<<(w*i) for i,x in enumerate(xs))
def vector(D,q,j):
 return hx(fold([D[j,k] for k in range(q+1)],256))
def record(a,b,c,d,w):
 return fold([a,b,c,d],18) + (int(w<0)<<72) + (abs(w)<<73)
