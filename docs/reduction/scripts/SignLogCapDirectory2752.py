"""Compare per-bucket insertion order with stable filtering."""


def check():
    buckets = [[] for _ in range(128)]
    labels = [((i * 87) % 128) + 128 * (i // 128) for i in range(128 * 256)]
    for x in labels:
        dst = buckets[x % 128]
        assert len(dst) < 256 and x not in dst
        dst.append(x)
    for k, xs in enumerate(buckets):
        assert xs == [x for x in labels if x % 128 == k]
        assert len(xs) == 256
    print(len(labels), "stable insertions")


if __name__ == "__main__":
    check()
