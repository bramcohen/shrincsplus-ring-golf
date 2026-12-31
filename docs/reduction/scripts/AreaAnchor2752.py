"""Decouple the scalar anchor spacing from the unit-bank stride."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from AreaStride2752 import s,bill,cost,F
from hashlib import sha256

def main():
    assert __debug__
    digest=sha256()
    for lane in s.lanes():
        L=lane['L']
        den=lane['x'][1]
        D=s.block(L)
        _,ref=bill(L,den,D)
        digest.update(f"{L} {lane['tag']} {ref}\n".encode())
        if L<=8:
            continue
        for d in (18,20,22,24,28,32,36,40,48):
            bits,v=bill(L,den,d)
            print(L,den,d,ref,v,float(F(v,ref)),cost(L,D)-cost(L,d),bits,flush=True)
    assert digest.hexdigest()=="a01d83ffdc87e75b9dd611d1df63bfe229144e4482b71bec6e443196bec395b1"
    print(digest.hexdigest())
if __name__=="__main__":
    main()
