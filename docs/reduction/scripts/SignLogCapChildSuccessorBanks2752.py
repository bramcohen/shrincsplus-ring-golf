"""Regression checks for SignLogCapChildSuccessorBanks2752.md."""

MASK = (1 << 32) - 1
CAP = 12250


def store(mem, address, value):
    assert address % 4 == 0 and 0 <= value <= MASK
    base = address & ~7
    shift = 8 * (address - base)
    mem[base] = (mem.get(base, 0) & ~(MASK << shift)) | (value << shift)


def load(mem, address):
    return (mem.get(address & ~7, 0) >> (8 * (address % 8))) & MASK


def check(height):
    mem = {}
    bases = [0x104000 + 72 * CAP * side for side in range(2)]
    frames = [0x101080, 0x1010C0]
    heads = [base + 32 * CAP for base in bases]
    chains = [[[] for _ in range(128)] for _ in bases]
    tags = {}
    live = {}
    for frame, base in zip(frames, bases):
        store(mem, frame, base)
        store(mem, frame + 4, base)
    for k in range(32):
        side, n = k % 2, k // 2
        frame = frames[side]
        z = bases[side] + 32 * n
        assert load(mem, frame + 4) == z and z not in tags
        tag = [0, 127, 0, 1, 127, 1, 64, 64][n % 8]
        tags[z] = tag
        live[z] = tuple(range(1 << (height - 1)))
        store(mem, z + 24, tag)
        store(mem, z + 28, 0)
        row = chains[side][tag]
        end = row[-1] + 28 if row else heads[side] + 4 * tag
        assert load(mem, end) == 0
        store(mem, end, z)
        row.append(z)
        store(mem, frame + 4, z + 32)
        for b, count in enumerate(((k + 2) // 2, (k + 1) // 2)):
            assert load(mem, frames[b]) == bases[b]
            assert load(mem, frames[b] + 4) == bases[b] + 32 * count
            for label, slots in enumerate(chains[b]):
                ptr = load(mem, heads[b] + 4 * label)
                for x in slots:
                    assert x == ptr and bases[b] <= x < bases[b] + 32 * count
                    assert load(mem, x + 24) == tags[x] == label
                    assert len(live[x]) == 1 << (height - 1)
                    ptr = load(mem, x + 28)
                assert ptr == 0
    for x in (0, 1, MASK, 0xABCDEF01):
        for y in (0, 1, MASK, 0x76543210):
            store(mem, 0, x)
            store(mem, 4, y)
            assert load(mem, 0) == x and load(mem, 4) == y


if __name__ == "__main__":
    for h in (4, 5, 6):
        check(h)
    print("OK: 96 appends, both banks, packed tags and frame halves")
