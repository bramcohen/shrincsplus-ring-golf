"""Translate oriented half-cone offsets back to the cut coordinate."""
count = 0
for c in range(1,9):
    for d in range(10-c):
        for q in range(2**c):
            for reverse in (False,True):
                for x in range(2**d+1):
                    y = 2**d*(q+1)-x if reverse else 2**d*q+x
                    assert 0<=y<=2**(c+d)
                    for source in (0,1024,2048):
                        sibling = (source*2**c+q)%2049
                        offset = 2**d-1-1024-x if reverse else 1024+x
                        site = (sibling*2**d+offset)%2049
                        assert (site-2**(c+d)*source)%2049==1024+y
                    count += 1
print(count,"oriented translations")
