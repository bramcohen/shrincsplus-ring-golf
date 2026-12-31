"""Test a dictionary shared across all W19.20 arithmetic trees."""
from pathlib import Path
import runpy

pilot = runpy.run_path(str(Path(__file__).with_name("ReaderLawBox2752.py")))
encode, decode = pilot["encode"], pilot["decode"]
base64, re, source = pilot["base64"], pilot["re"], pilot["source"]
digest = pilot["sha256"]()
seen = {}
table = []
hits = packed = original = 0


def pad(buf):
    return base64.b85encode(buf + bytes(-len(buf) % 4))


def compress(blob, w, height):
    global hits
    buf = base64.b85decode(blob)
    out = bytearray()
    p = 0
    for _ in range(height):
        if buf[p] == 0:
            p += 1
            out.append(0)
            continue
        assert buf[p] == 1
        lengths = int.from_bytes(buf[p+5:p+13], "little")
        end = p + 13 + sum((lengths >> (4*j)) % 16 for j in range(16))
        raw = buf[p:end]
        p = end
        key = (w, raw)
        if key in seen:
            hits += 1
            out.extend((512 + seen[key]).to_bytes(2, "big"))
        else:
            seen[key] = len(seen)
            out.extend(raw)
    assert pad(buf[:p]) == blob
    return pad(out)


def expand(blob, w, height):
    buf = base64.b85decode(blob)
    out = bytearray()
    p = 0
    for _ in range(height):
        tag = buf[p]
        p += 1
        if tag == 0:
            out.append(0)
        elif tag == 1:
            size = 12 + sum((v >> 4) + v % 16 for v in buf[p+4:p+12])
            raw = buf[p-1:p+size]
            assert len(raw) == size+1
            p += size
            table.append((w,raw))
            out.extend(raw)
        else:
            i = 256*(tag-2) + buf[p]
            p += 1
            width, raw = table[i]
            assert w == width
            out.extend(raw)
    assert pad(buf[:p]) == blob
    return pad(out)


for b in range(14):
    spec = re.search(rf"def box{b} : LawBox := ⟨(\d+),(\d+),(\d+),\d+,t{b}⟩", source)
    C,H,M = map(int,spec.groups())
    row = re.search(rf"^def t{b} .*?$", source, re.M)[0]
    words = re.findall(r"0x[0-9a-f]+", row)
    assert len(words) == C*M
    for i, word in enumerate(words):
        c,m = divmod(i,M)
        w = max(8,62-3*c-2*m)+8
        x = int(word,16)
        first = encode(x,w,H)
        data = compress(first,w,H)
        again = expand(data,w,H)
        assert again == first and decode(again,w,H) == x
        assert b'"' not in data and b'\\' not in data
        original += len(first)
        packed += len(data)
        digest.update(data+b"\n")
assert len(table) == len(seen)
print(len(table), hits, original, packed, original-packed, digest.hexdigest())
