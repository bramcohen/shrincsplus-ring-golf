"""Rebuild all 64 retained rank profiles from their four alphabets."""
from collections import Counter
import re
import subprocess

assert __debug__


def source(module):
    return subprocess.check_output(["git","show",f"b24ab5a60:src/{module}.lean"], text=True)


alphabet = source("Alias29Alphabet")
cert = source("Uniform2752RetainedRankPacking")
stats = Counter()
for group, (name, n, z) in enumerate((("top",255,0),("second",255,1),("middle",1445,2),("last",2025,8))):
    packed = int(re.search(rf"^def {name} : Nat := (0x[0-9a-f]+)$", alphabet, re.M)[1], 16)
    words = [tuple((packed >> (16*q+4*j)) & 15 for j in range(4)) for q in range(n)]
    all_bits = (1 << n)-1
    masks = [[sum(1 << q for q,y in enumerate(words) if y[j] < v) for v in range(16)] for j in range(4)]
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
                            low += bits.bit_count() << (3+r-d)
                    high = bits.bit_count() << r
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
