"""Measure alternative encodings of the largest generated families on the S2 tree."""
import argparse
import base64
from collections import defaultdict
from pathlib import Path
import re
import lzma
import subprocess

def inflate(s):
    src=base64.b85decode(s)
    out=bytearray()
    i=0
    while i<len(src):
        tag=src[i]
        i+=1
        if tag<128:
            if i+tag+1>len(src):
                raise ValueError("truncated literal")
            out.extend(src[i:i+tag+1])
            i+=tag+1
        else:
            dist=int.from_bytes(src[i:i+2],"big")
            i+=2
            if not 0<dist<=len(out) or i>len(src):
                raise ValueError("invalid distance")
            for _ in range(tag-125):
                out.append(out[-dist])
    return bytes(out)


def families(folder):
    rx=re.compile(rb"^namespace ([^\n]+)\n",re.M)
    result=defaultdict(list)
    for path in sorted(folder.rglob("*.lean")):
        blob=path.read_bytes()
        for hit in rx.finditer(blob):
            ns=hit[1]
            if re.fullmatch(rb'Uniform2752InteriorBandSieveBinsData\d+',ns):
                key="Bins"
            elif re.search(rb'\.S1b\.[^.]+$',ns) and not ns.endswith(b'.Codec'):
                key="Load"
            elif re.search(rb'\.Fast\.Bank\.Run\.[^.]+\.N\d+$',ns):
                key="Frames"
            else:
                continue
            end=b'\nend '+ns+b'\n'
            pos=blob.find(end,hit.end())
            if pos<0:
                continue
            chunk=blob[hit.start():pos+len(end)]
            if key=="Frames" and b' : Frame:=' not in chunk:
                continue
            if key=="Load" and b' : String:=' not in chunk:
                continue
            result[key].append(chunk)
    return result


def measure(data):
    filt=[dict(id=lzma.FILTER_LZMA2,preset=4,dict_size=1<<20,pb=0)]
    code=lzma.compress(data,format=lzma.FORMAT_RAW,filters=filt)
    text=base64.b85encode(code)
    back=lzma.decompress(base64.b85decode(text),format=lzma.FORMAT_RAW,filters=filt)
    if back!=data:
        raise ValueError("round trip")
    return len(text)


PIN="e14a14b9617168f9055f850be9b8a6d0be7b5c2f"
GROUPS={"Bins": r"Uniform2752InteriorBandSieveBinsData\d+",
        "Load": r"Uniform2752S1bLoad\d+Data", "Frames": r"LateDirectFrames\d+"}


def read_sources():
    names=subprocess.check_output(["git","ls-tree","--name-only",PIN+":src"]).decode().splitlines()
    groups=defaultdict(list)
    for name in names:
        for k,pattern in GROUPS.items():
            if re.fullmatch(pattern+r"\.lean",name):
                groups[k].append(name)
    for k,files in sorted(groups.items()):
        refs="".join(f"{PIN}:src/{name}\n" for name in files)
        out=subprocess.check_output(["git","cat-file","--batch"],input=refs.encode())
        pos=0
        blobs=[]
        for _ in files:
            end=out.index(b"\n",pos)
            _,kind,size=out[pos:end].split()
            if kind!=b"blob":
                raise ValueError("missing source")
            pos=end+1+int(size)
            blobs.append(out[end+1:pos])
            pos += 1
        yield k,blobs


def record(fields):
    return b"".join(len(s).to_bytes(4,"little")+s for s in fields)


def frame_fields(block):
    for value in re.findall(rb"\b0[xX]([a-fA-F0-9]{32,})\b",block):
        n=int(value,16)
        # Same strict saving test as Base85PackR3.
        digits=0
        power=1
        while power<=n:
            power*=85
            digits+=1
        if digits+len(b'(Uniform2752.Base85.decodeNat "")') < len(value)+2:
            yield digits,n.to_bytes((n.bit_length()+7)//8,"little")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--venue",type=Path,help="add final namespace byte measurements")
    args=parser.parse_args()
    counts={}
    for k,blocks in read_sources():
        old=new=entries=0
        for block in blocks:
            if k=="Frames":
                pairs=list(frame_fields(block))
                fields=[raw for _,raw in pairs]
                old+=sum(length for length,_ in pairs)
            else:
                strings=re.findall(rb' : String := "([^"]+)"',block)
                old+=sum(map(len,strings))
                fields=[inflate(s) for s in strings]
            if not fields and k=="Bins" and b"decode" not in block:
                continue
            if not fields:
                raise ValueError(k)
            entries+=len(fields)
            new+=measure(record(fields))
        counts[k]=(entries,old)
        print(k,len(blocks),entries,old,new,old-new,flush=True)
    if args.venue:
        for k,blocks in sorted(families(args.venue).items()):
            pattern=rb'decodeNat "([^"]+)"' if k=="Frames" else rb' : String:="([^"]+)"'
            strings=[s for block in blocks for s in re.findall(pattern,block)]
            if counts[k]!=(len(strings),sum(map(len,strings))):
                raise ValueError((k,counts[k],len(strings),sum(map(len,strings))))
            print(k,"namespace",len(blocks),sum(map(len,blocks)))


if __name__=="__main__":
    main()
