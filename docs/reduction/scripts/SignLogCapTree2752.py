"""Enumerate all owner paths, including both top entry choices."""

paths = 0
for top in (3, 4, 5):
    for r in range(1 << (top + 1)):
        parent = 1
        seen = []
        for j in range(top, -1, -1):
            chosen = 2*parent + ((r >> j) & 1)
            sibling = chosen ^ 1
            assert chosen // 2 == sibling // 2 == parent
            seen.append(sibling)
            parent = chosen
        assert parent == (1 << (top + 1)) + r
        assert seen == [((parent >> (top-q)) ^ 1) for q in range(top+1)]
        paths += 1
print(paths, "complete owner paths")
