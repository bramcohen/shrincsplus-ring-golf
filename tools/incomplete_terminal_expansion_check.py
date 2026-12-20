"""Each allowed guard role and predecessor choice decodes to the same center flag."""
from itertools import product

rows = {}
for lag in (0,1):
    for off in ((0,1024,1025) if lag==0 else (1024,1025,1026)):
        for bits in product(range(2),repeat=2-lag):
            for branch in range(2**lag):
                if lag:
                    x,b = divmod(off+2049*branch,2)
                    tile = (x,b,bits[0])
                else:
                    tile = (off,*bits)
                assert (tile[0]==0)==(off==0)
                assert tile not in rows
                rows[tile] = (lag,off,bits,branch)
assert len(rows) == 24
print(len(rows), "injective, flag-preserving guard tiles")
