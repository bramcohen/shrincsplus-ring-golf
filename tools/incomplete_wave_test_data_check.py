"""Check the limits used by the selected repair slot classes."""
count = 0
for cut in (28, 32):
    for p in range(30):
        for i in range(1, 5):
            t = cut+i
            for inner in (False, True):
                if inner and i == 4:
                    continue
                top = 7 if inner else 8 if t <= 34 else min(7, 9-i+(p <= 10)+(p <= 5))
                assert 2+inner <= top <= 8-inner
                for d in range(2+inner, top+1):
                    assert t+d < 44
                    for generation in (d-1, d):
                        if i+d > 4:
                            assert i+generation >= 4
                        count += 1
print(count, "retained generation cases checked")
