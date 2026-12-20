"""Verify grant and residual class widths at the actual horizons."""
def check():
    count = 0
    for scale in (1, 2):
        for last in range(9):
            d = 512//2**last
            for j in range(14):
                raw = 1024*scale//2**j
                net = max(0, 1024//2**j-d) if j <= last else 0
                assert raw <= scale*(d+net)
                for i in range(1, 5):
                    if raw <= scale*2**i:
                        assert raw <= scale*(d+max(0, 2**i-d))
                    count += 1
    print(count, "class and exclusion grants")


if __name__ == "__main__":
    check()
