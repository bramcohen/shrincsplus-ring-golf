"""Test release offsets, zero dates and the final centered class."""
count = 0
for flip in (False,True):
    for base in range(2049):
        for d in range(-4,5):
            source = (base+(-d if flip else d))%2049
            actual = (base-source if flip else source-base)%2049
            assert [e for e in range(-4,5) if e%2049==actual]==[d]
            assert (d==0)==(base==source)
            for t in (0,1,2):
                centered = t==2 and d==0
                assert centered == (t==2 and base==source)
            count += 1
print(count, "release state comparisons checked")
