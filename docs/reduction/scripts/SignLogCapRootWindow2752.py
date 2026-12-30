"""Match tree child addresses at each physical index."""
for base in (0x92040, 0x101040):
    for j in range(12250):
        for left in (True, False):
            step = 2*j + int(not left)
            draw = base+64+64*(step%2)
            peer = base+64+64*(1-step%2)
            assert draw == base+(64 if left else 128)
            assert peer == draw ^ 64
            assert step < 2**32
print("49000 owner and lower frame choices")
