"""Check every residue for each relevant length, including negative offsets."""
count = 0
for n in range(23):
    size = 2**n
    def wraps(d):
        return size//2049+int(d%2049<size%2049)
    for d in range(2049):
        assert wraps(d)==wraps(size-1-d)
        assert wraps(d)==wraps(d-2049*3)
        count += 1
print(count, "reflected wrap counts checked")
