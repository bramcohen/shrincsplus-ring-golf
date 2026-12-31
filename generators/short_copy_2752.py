"""Minimum-byte encoding with two-byte copies for nearby matches."""
import base64
from collections import defaultdict


def encode(data):
    L,W,B = 32,4,128
    n=len(data)
    assert n < 65536
    order=sorted(range(n),key=lambda i:data[i:i+258-B])
    prev=[-1]*n
    fol=[-1]*n
    for i,j in zip(order,order[1:]):
        prev[j],fol[i]=i,j
    cost=[0]*(n+1)
    steps=[None]*n
    buckets=defaultdict(list)
    for i in range(n):
        buckets[data[i:i+2]].append(i)
    limit=1+(B-L)//W
    for i in reversed(range(n)):
        # Active lexicographic neighbors suffice for the unrestricted maximum.
        a,b=prev[i],fol[i]
        if a>=0:fol[a]=b
        if b>=0:prev[b]=a
        best=min((1+k+cost[i+k],k,0) for k in range(1,min(L,n-i)+1))
        for j in a,b:
            if j<0:continue
            k=0
            while k<min(258-B,n-i) and data[i+k]==data[j+k]:k+=1
            if k>=3:best=min(best,(3+cost[i+k],k,i-j))
        # For short copies inspect all possible two-byte starts within 1024.
        pool=buckets[data[i:i+2]]
        assert pool.pop()==i
        found=1
        for j in reversed(pool):
            if i-j>256*W or found>=min(limit,n-i):break
            if data[i+found]!=data[j+found]:continue
            k=2
            while k<min(limit,n-i) and data[i+k]==data[j+k]:k+=1
            if k>found:
                found=k
                best=min(best,(2+cost[i+k],k,i-j))
        cost[i],steps[i]=best[0],best[1:]
    out=bytearray()
    i=0
    while i<n:
        k,d=steps[i]
        if not d:
            out.append(k-1)
            out.extend(data[i:i+k])
        elif k<=limit and d<=256*W:
            out.extend([L+W*(k-2)+(d-1)//256,(d-1)%256])
        else:
            out.append(B+k-3)
            out.extend(d.to_bytes(2,'big'))
        i+=k
    assert len(out)==cost[0]
    return base64.b85encode(out).decode('ascii')


def decode(text):
    src = base64.b85decode(text)
    out = bytearray()
    i = 0
    while i < len(src):
        tag = src[i]
        i += 1
        if tag < 32:
            out.extend(src[i:i+tag+1])
            i += tag+1
            continue
        if tag < 128:
            count = 2 + (tag-32)//4
            d = 1 + (tag%4)*256 + src[i]
            i += 1
        else:
            count = tag-125
            d = 256*src[i] + src[i+1]
            i += 2
        assert 0 < d <= len(out)
        for _ in range(count):
            out.append(out[-d])
    assert i == len(src)
    return bytes(out)
