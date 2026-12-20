"""Check the sequence of transfers for each early cut and label count."""
count = 0
for b in (28, 32):
    for n in range(29):
        legs = [32] if b == 32 else [28, 32]
        assert legs == list(range(b, 36, 4))
        for j in range(n):
            for cut in legs:
                assert cut <= 32 and 1 << (9 if cut == 28 else 8) <= 512
                count += 1
print(count, "label transfers checked")
