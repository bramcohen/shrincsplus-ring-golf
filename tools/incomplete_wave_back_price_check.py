"""The actual class return fee dominates the common width bound."""
count = 0
for b in (28, 32):
    for i in range(1, 5):
        for inner in (False, True):
            if inner and i == 4:
                continue
            tail = (0 if b+i == 35 else -1) if inner else max(-1, b+i-35)
            for d in range(2+inner, 9):
                assert 3 << d <= 3 << (d+1+tail)
                count += 1
print(count, "actual width prices checked")
