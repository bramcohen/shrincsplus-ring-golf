"""Regenerate the complete interior packed lookup in reverse date order."""
import re
import subprocess


def unpack(n,z):
    total = last = 0
    for i in range(n):
        tag,z = z%4,z>>2
        if tag == 3:
            b,z = z%256,z>>8
            last,z = z%(1<<b),z>>b
        else:
            last = (0,1<<48,last)[tag]
        total += last << (174*i)
    assert z == 0
    return total


def main():
    assert __debug__
    src = subprocess.check_output(["git","show",
        "315d20a4c:src/Uniform2754OutsideStoredInteriorPacked.lean"]).decode()
    pool, old = {}, {}
    p = None
    for line in src.splitlines():
        m = re.search(r"read 174 (\d+) (0x[\da-f]+)",line)
        if m:
            val = unpack(int(m[1]),int(m[2],16))
        if line.startswith("private def reusedWord"):
            assert m
            pool[line.split()[2]] = val
        if m := re.fullmatch(r"  \| (\d+) => match b with",line):
            p = int(m[1])
        if m := re.match(r"    \| (\d+) => (.*)",line):
            b = int(m[1])
            assert (p,b) not in old
            old[p,b] = pool[m[2]] if m[2] in pool else val
    # Tokens are distinct even when they yield identical intervals.
    tokens = [((2*x-1) << (9-i), (((2*x+1) << (9-i))+15)//16)
              for i in range(10) for x in range(2**i+1)]
    rows = [[(l,z) for l,z in tokens if l < 16*b+37 and b < z] for b in range(62)]
    new = {}
    terms = 0
    for a in reversed(range(62)):
        assert len(rows[a]) <= 64
        for b in sorted({z for l,z in rows[a]}):
            assert a < b
            if b >= 62:
                continue
            children = [z for l,z in rows[b] if l >= 16*a+37]
            terms += len(children)
            new[a+1,b] = sum(1 if z >= 62 else new[b+1,z] for z in children) << 174
    print(len(tokens),sum(map(len,rows)),len(new),terms,max(x.bit_length() for x in new.values()))
    assert new == old


if __name__ == "__main__":
    main()
