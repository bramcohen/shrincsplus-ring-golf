"""Check stable head-list discovery with missing side records."""


def check():
    for mod in (128, 124, 78, 90):
        for n, m in ((0, 5), (7, 0), (513, 422), (459, 501)):
            left = [(i*37) % mod for i in range(n)]
            right = [(i*41) % mod for i in range(m)]
            buckets = [[[] for _ in range(mod)] for _ in range(2)]
            seen = []
            for j in range(max(n, m)):
                if j < n:
                    buckets[0][left[j]].append(j)
                    seen.extend((j, y) for y in buckets[1][left[j]])
                if j < m:
                    buckets[1][right[j]].append(j)
                    seen.extend((x, j) for x in buckets[0][right[j]])
            actual = [(i, j) for i in range(n) for j in range(m) if left[i] == right[j]]
            actual.sort(key=lambda t: (max(2*t[0], 2*t[1]+1), min(2*t[0], 2*t[1]+1)))
            assert seen == actual
    print("16 asymmetric bucket sweeps")


if __name__ == "__main__":
    check()
