"""Recover terminal CSVs from public Lean frame literals."""
from argparse import ArgumentParser
from pathlib import Path
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(30000)

PREFIX = "Uniform2754ChainOrderedProofNative"
MEMO = "Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo"


def source(n):
    joint = "Joint" if n >= 9 else ""
    yield "import CensusExport"
    yield f"import {PREFIX}Portable{joint}Join{n}"
    yield "set_option maxHeartbeats 30000000"
    yield "set_option maxRecDepth 64000"
    for b in range(8,11):
        for c in range(4):
            if c == 3:
                base = f"{MEMO}.Portable.Q{n}P{4*b+c}"
                fine, pool = "F", ("M" if n >= 9 else "Gp")
            else:
                base = f"{MEMO}.FramesQ{n}T{4*b+c+1}BP"
                fine, pool = "keptBatches", "otherBatches"
            yield f"#census_frames {b} {c} good {base}.{fine}"
            yield f"#census_frames {b} {c} safe {base}.{pool}"


def records(lines,n):
    rows = {}
    for line in lines:
        if not line.startswith("CENSUS "):
            continue
        _,block,column,kind,keys,length,values = line.split()
        b,c,codes,count,prices = map(int,(block,column,keys,length,values))
        if kind not in ("good","safe") or not 8 <= b <= 10 or not 0 <= c < 4:
            raise ValueError("invalid frame")
        for _ in range(count):
            codes,key = divmod(codes,1 << 26)
            prices,value = divmod(prices,1 << 2048)
            point,i = divmod(key,2)
            tag,coords = divmod(point,1 << 20)
            k,x,y,z = ((coords >> shift) % 32 for shift in (0,5,10,15))
            label = "kept" if kind == "good" else "other"
            if k+x+y+z > n or tag >= 27 or (label == "other" and (y or z or tag)):
                raise ValueError("invalid terminal key")
            index = n,b,i,k,x,y,z,tag,label,c
            if index in rows:
                raise ValueError("duplicate terminal key")
            rows[index] = value
        if codes or prices:
            raise ValueError("trailing frame data")
    if {key[1] for key in rows} != {8,9,10}:
        raise ValueError("missing block")
    for key in sorted(rows):
        if any((*key[:-1],c) not in rows for c in range(4)):
            raise ValueError("missing column")
        yield ",".join(map(str,(*key,rows[key])))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("n", type=int, choices=range(7,29))
    p.add_argument("output", type=Path)
    p.add_argument("--log", type=Path)
    opt = p.parse_args()
    n = opt.n
    if opt.log is None:
        path = opt.output/f"CensusFrames{n}.lean"
        content = list(source(n))
    else:
        suffix = "Rounded" if n < 9 else "Joint"
        path = opt.output/f"{PREFIX}Q{n}{suffix}.csv"
        content = ["q,b,i,k,x,y,z,tag,kind,c,numerator"]
        with opt.log.open() as stream:
            content.extend(records(stream,n))
    path.write_text("\n".join(content)+"\n", encoding="ascii")


if __name__ == "__main__":
    main()
