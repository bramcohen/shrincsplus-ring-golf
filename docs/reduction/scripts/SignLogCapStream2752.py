"""Check alternating insertion order independently of matching labels."""
from itertools import product


def check():
    cases = 0
    for a, b in product(range(4), repeat=2):
        for mask in range(1 << (a*b)):
            pairs = [(i, j) for i in range(a) for j in range(b) if (mask >> (i*b+j)) & 1]
            expected = sorted(pairs, key=lambda p: (max(2*p[0], 2*p[1]+1), min(2*p[0], 2*p[1]+1)))
            blocks = []
            for i in range(max(a, b)):
                blocks.append([(i, j) for j in range(i) if (i, j) in pairs])
                blocks.append([(j, i) for j in range(i+1) if (j, i) in pairs])
            for limit in range(a*b+2):
                seen = []
                for chunk in blocks:
                    seen += chunk[:max(0, limit-len(seen))]
                assert seen == expected[:limit]
                cases += 1
    print(cases, "capped orders")


if __name__ == "__main__":
    check()
