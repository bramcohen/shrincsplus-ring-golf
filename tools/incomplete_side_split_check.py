"""Check that left and reflected right fees can share a threshold function."""
pairs = 0
for j in range(11):
    for x in range(2**j+1):
        w = 2**(10-j)
        left = max(0, (2*x-1)*w)
        right = min(2048, (2*x+1)*w)
        opposite = min(2048, (2*(2**j-x)+1)*w)
        assert opposite == 2048-left
        for length in range(1, 9):
            # The two closed ranges for the gap start cannot overlap.
            assert 2048-length-opposite < right
            pairs += 1
print(f"{pairs} threshold splits passed")
