"""Check owner sweep reserves on all bucket lengths."""

for n in range(257):
    left = 15 + 38*n + 18
    assert left <= 9761
    left -= 15
    for j in range(n):
        left -= 19
        assert left >= 19
        left -= 19
        assert left == 38*(n-j-1)+18
    assert left == 18
print("257 bucket lengths, maximum 9761 traversal steps")
