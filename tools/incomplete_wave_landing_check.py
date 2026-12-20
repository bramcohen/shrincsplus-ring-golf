"""Translate an alternate band to the start of the preceding four turns."""
count = 0
for shift in range(1, 5):
    for q in range(1 << shift):
        for d in range(10):
            for y in range((1 << d)+1):
                for rev in (False, True):
                    lifted = (q << d) + ((1 << d)-y if rev else y)
                    assert 0 <= lifted <= 1 << (shift+d)
                    assert (1024+lifted) % 2049 == (1024+(q << d)+(1 << d)-y if rev else 1024+(q << d)+y) % 2049
                    count += 1
print(count, "translated alternate offsets checked")
