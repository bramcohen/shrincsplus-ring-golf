"""Check the directory membership split with shared subtrees."""
for depth in range(5):
    def paths(root, n):
        if n == 0:
            return {root}
        return {root} | paths(root//2, n-1) | paths(root//2+1, n-1)
    old = [paths(256+i, depth) for i in range(128)]
    new = paths(512, depth)
    for k in range(128):
        for i in range(128):
            roots = [256+i] + ([512] if i == k else [])
            actual = set().union(*(paths(x, depth) for x in roots))
            assert actual == (old[i] | new if i == k else old[i])
print("81920 directory membership splits")
