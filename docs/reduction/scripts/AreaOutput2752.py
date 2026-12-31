"""Measure the decimal area outputs and compare all sixty cap totals."""
import base64
import sys
import subprocess
from pathlib import Path
from hashlib import sha256

sys.path.insert(0,str(Path(__file__).resolve().parent))
import D1Schedule2752 as schedule
sg = schedule.sg


def main(exe,emit=None):
    assert __debug__
    digest = sha256()
    fields = full = aligned = sweeps = peak = 0
    payload = raw = 0
    for lane in schedule.lanes():
        L,h,p = lane["L"],lane["h"],lane["p"]
        D = schedule.block(L)
        I,E = sg.nodeTables(schedule.F(*lane["base"]),p,schedule.F(*lane["x"]),h,16384)
        P = dict(schedule.template(L),L=L+D-1,h=h,p=p,I=I,E=E,D=D)
        schedule.guards(P)
        bits,work,shift = (P[k] for k in ("bits","work","shift"))
        rows = [f"{L} {D} {bits} {work} {shift}"]
        for j in range(11):
            rows.append(" ".join(str(sg.units(P,0,j,d)) for d in range(2049)))
        for e in range(2048):
            j,x = sg.decode(e)
            a,b = sg.base(j,x,p)
            rows.append(f"{j} {sg.start(e)} {sg.upw(a<<shift,b)} {sg.upw(a<<shift,b*16384)}")
        data = subprocess.check_output([exe],input="\n".join(rows)+"\n",text=True)
        N = 2049-L
        left,right = [list(map(int,line.split())) for line in data.splitlines()]
        assert len(left)==len(right) and N<=len(left)<=2048
        if emit is not None:
            emit(lane,left,right)
        bill = sum(x*y for x,y in zip(left[:N],reversed(right[:N]),strict=True))
        digest.update(f"{L} {lane['tag']} {bill}\n".encode())
        size = D*P["S"]
        k = (N+size-1)//size
        sweeps += 2*k
        for side in (left,right):
            fields += N
            peak = max(peak,max(side))
            for start in range(0,N,size):
                part = side[start:min(N,start+size)]
                z = 0
                for word in reversed(part):
                    z = (z<<word.bit_length())+word
                    z = (z<<7)+word.bit_length()
                buf = z.to_bytes((z.bit_length()+7)//8,"big")
                payload += len(base64.b85encode(buf))
                raw += len(hex(z))
                assert int.from_bytes(base64.b85decode(base64.b85encode(buf)),"big")==z
                for word in part:
                    w,z = z%128,z>>7
                    assert w==word.bit_length() and z%(1<<w)==word
                    z >>= w
                assert z==0
            aligned += sum(len(str(z))+1 for z in side[:N])
            assert min(2048,k*size)==len(side)
            full += sum(len(str(z))+1 for z in side)
    print(fields,sweeps,peak,full,aligned,payload,raw,digest.hexdigest())
    assert digest.hexdigest()=="a01d83ffdc87e75b9dd611d1df63bfe229144e4482b71bec6e443196bec395b1"


if __name__=="__main__":
    main(sys.argv[1])
