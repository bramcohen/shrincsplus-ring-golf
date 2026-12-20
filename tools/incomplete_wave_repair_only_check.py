"""Earlier snapshots never start after an isolated repair test observation."""
count = 0
for b, word in ((28, 28), (28, 32), (32, 32)):
    for start in (0, 4):
        for late in (0, 4):
            if b == word and start != late:
                continue
            assert b+start <= word+late
            for i in range(1, 5):
                for tier in range(2, 9):
                    if (i+tier <= 4) == (late == 0):
                        assert word+late <= word+i+tier-1
                        count += 1
print(count, "isolated repair timings checked")
