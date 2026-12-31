"""First input AreaSides stdout, second input AreaMerge stdout."""
import sys
from pathlib import Path
from hashlib import sha256
def read(name,digest):
    data=Path(name).read_bytes()
    assert sha256(data).hexdigest()==digest
    rows=[line.split() for line in data.decode().splitlines()[:-1]]
    assert len(rows)==60
    return rows
a=read(sys.argv[1],"d648d604ea697fa6c8224f50e3fc91e8f46449f55d1e65d0a9ce4548508f7fca")
b=read(sys.argv[2],"92e7cf86903400b9da521010a97aedb5220813d69c46b772a193f959cb15e331")
for x,y in zip(a,b,strict=True):
    assert x[:4]==y[:4] and max(int(x[5]),int(y[5]))<=int(x[2])
    if int(x[4])<int(y[4]):
        z=int(y[6],16)
        x[4:6]=y[4:6]
        x[6]=hex(sum(((z>>(2*i))&3)*5<<(4*i) for i in range((z.bit_length()+1)//2)))
    print(*x)
print(sum(len(x[-1])+2 for x in a))
for t in [a[:4],a[4:20],a[20:],a]:
    print(len(t),sum(int(x[4]) for x in t),sum(int(x[4])-4000000 for x in t))
