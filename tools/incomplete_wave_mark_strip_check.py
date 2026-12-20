"""Reflected and direct offsets each form one interval modulo the ring."""
count = 0
for rev in (False, True):
    for d in range(9):
        for q in range(16):
            for length in (1, 2, 5, 9, 17, 33, 65, 127):
                for first in (0, 1, 128):
                    def mark(x):
                        return 1024+(((q+1) << d)-x if rev else (q << d)+x)
                    base = mark(first+length-1 if rev else first) % 2049
                    for i in range(length):
                        z = length-1-i if rev else i
                        assert (base+z) % 2049 == mark(first+i) % 2049
                        count += 1
print(count, "marker interval offsets checked")
