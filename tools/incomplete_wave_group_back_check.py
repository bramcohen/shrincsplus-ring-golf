"""Each actual earlier role has an index in the corresponding count interval."""
count = 0
for gap in range(1, 10):
    for base in (0, 1024, 2048):
        for n in (1, 2, 5, 9):
            for i in range(n):
                for bits in range(1 << gap):
                    t = ((base+i) << gap)+bits
                    assert base << gap <= t < (base+n) << gap
                    assert t % 2049 == ((((base+i) % 2049) << gap)+bits) % 2049
                    count += 1
print(count, "returned marker encodings checked")
