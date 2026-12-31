"""Check a single normalized triangle behind both Rim grids."""
import base64
import re
import subprocess


def read_grid(oid, n):
    text = subprocess.check_output(["git", "cat-file", "blob", oid]).decode()
    rows = {}
    for label, line in re.findall(r"^private def (g\d\d_\d+) : List ℤ := \[(.*)\]$", text, re.M):
        assert label not in rows and re.fullmatch(r"0x[\da-f]+(,0x[\da-f]+)*", line)
        rows[label] = [int(s,16) for s in line.split(",")]
    keys = [f"g{a}{b}_{c}" if a != b or a < 2 else "[]"
            for b in range(4) for a in range(b+1) for c in range(n+1)]
    assert text.split("def grid : Cap.Grid := [")[1].splitlines()[0] == ",".join(keys)+"]"
    assert set(rows) == set(keys)-{"[]"}
    result = {}
    for label, row in rows.items():
        c = int(label.split("_")[1])
        assert len(row) == n+1-c
        for h, v in enumerate(row):
            result[label,c,h] = v
    return result


def packed(values):
    stream = bytearray()
    for v in values:
        b = (v.bit_length()+7)//8
        stream.extend(b.to_bytes(2, "big"))
        stream.extend(v.to_bytes(b, "big"))
    encoded = base64.b85encode(stream)
    assert base64.b85decode(encoded) == stream
    return len(encoded)


def main():
    assert __debug__
    small = read_grid("ad76458feb5fcb96fc5c889214b50393513077fa",28)
    full = read_grid("f8af04fdb19f10c2e060e0f0910785bbbad252a7",34)
    assert len(small) == 3480 and len(full) == 5040
    radix = 1020*32400
    norm = {}
    for (label,c,h), x in full.items():
        y,r = divmod(x, radix**(34-c-h))
        assert not r
        norm[label,c,h] = y
    for (label,c,h), x in small.items():
        assert x == norm[label,c,h] * radix**(28-c-h)
    print(len(small), len(full), sum(len(hex(v))-len(hex(norm[k])) for k,v in full.items()))
    a,b = packed(full.values()),packed(norm.values())
    print(a,b,a-b)


if __name__ == "__main__":
    main()
