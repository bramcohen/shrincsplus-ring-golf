"""Rebuild 64 rank profiles with sparse 16-bit flags, adapting ReaderRankProfiles at 593f0b286."""
from collections import Counter
import re
from pathlib import Path
import sys

assert __debug__


def source(module):
    return (Path(sys.argv[1])/(module+".lean")).read_text()


alphabet = source("Alias29Alphabet")
cert = source("Uniform2752RetainedRankPacking")
stats = Counter()
for group, (name, n, z) in enumerate((("top",255,0),("second",255,1),("middle",1445,2),("last",2025,8))):
    packed = int(re.search(rf"^def {name} : Nat := (0x[0-9a-f]+)$", alphabet, re.M)[1], 16)
    words = [tuple((packed >> (16*q+4*j)) & 15 for j in range(4)) for q in range(n)]
    all_bits = ((1 << (16*n))-1)//65535
    masks = []
    for j in range(4):
        digits = (packed >> (4*j)) & (15*all_bits)
        masks.append([(((15+v)*all_bits-digits) >> 4) & all_bits for v in range(16)])
    for missing in range(16):
        key = f"{group}_{missing}"
        labels = {}
        counts = []
        index = 0
        cache = {}
        for q,t in enumerate(words):
            if t not in cache:
                value = 0
                for r in range(5):
                    bits = all_bits
                    low = 0
                    for d in range(r,4):
                        if missing & (1 << d):
                            bits &= masks[d][t[d]]
                        else:
                            low += (bits%65535) << (3+r-d)
                    high = (bits%65535) << r
                    assert low < 65536 and high < 65536
                    value += (low + (high << 16)) << (32*r)
                cache[t] = value
            value = cache[t]
            if value not in labels:
                labels[value] = len(labels)
                counts.append(0)
            ix = labels[value]
            index += ix << (12*q)
            counts[ix] += 1
        assert len(counts) <= n < 4096 and sum(counts) == n
        table = sum((counts[ix] + (value << 12)) << (172*ix) for value,ix in labels.items())
        for prefix, actual in (("data",table),("indices",index)):
            literal = re.search(rf"^def {prefix}{key} : ℕ := (0x[0-9a-f]+)$",cert,re.M)[1]
            assert actual == int(literal,16), (prefix,key)
            stats[prefix] += len(literal)
        miss = ",".join(str(j) for j in range(4) if missing & (1 << j))
        expr = "{"+miss+"}" if miss else "∅"
        assert f"checkProfile {z} {expr} {len(counts)} data{key} indices{key} = true" in cert
        stats["profiles"] += 1
        stats["rows"] += len(counts)
        stats["max_rows"] = max(stats["max_rows"], len(counts))
        stats["words"] += n
        stats["unique_evaluations"] += len(cache)
print(dict(stats))
