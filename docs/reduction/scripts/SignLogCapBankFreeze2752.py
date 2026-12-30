"""Check the sparse footprint with a shared child and a later terminal write."""
for n in (0,1,2,127,128,255,256):
    base = 0x104000
    heads = [base+4*i for i in range(128)]
    roots = [0x110000+32*i for i in range(n)]
    tree = set(roots)
    if roots:
        tree.update((0x120000,0x120020))
    keep = {0x101088} | {q & ~7 for q in heads}
    keep |= {q+24 for q in roots}
    keep |= {q+i for q in tree for i in (0,8,16)}
    assert len(keep) <= 129+n+3*len(tree)
    new = 0x110000+32*n
    before = {q:q for q in keep}
    after = before.copy()
    for i in (0,8,16,24):
        after[new+i] = i
    assert all(after[q] == before[q] for q in keep)
    tail = roots[-1]+28 if roots else heads[0]
    after[tail & ~7] = new
    assert {q for q in keep if before[q]!=after[q]} == {tail & ~7}
    assert all(after[q+i] == before[q+i] for q in tree for i in (0,8,16))
print("7 directory lengths with fresh writes and a terminal update")
