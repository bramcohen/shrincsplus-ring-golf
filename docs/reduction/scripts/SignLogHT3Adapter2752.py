"""Check the walk's static inputs at the first return to frame 256."""

rows = [(2, 524288, 0), (4, 256, 7183), (8, 128, 1492), (16, 56, 543),
        (32, 32, 263), (64, 16, 180), (103, 16, 144), (128, 1, 144),
        (206, 1, 140), (256, 1, 14), (412, 1, 13), (824, 0, 5)]
start = 0xc0000
previous = 0x9ee00
for j in range(1, 824):
    modulus, capacity = next((m, c) for end, m, c in rows if j < end)
    count = int(j == 512)
    step = int(j == 256)
    cursor = 0
    limit = start + 32*capacity
    assert previous <= start <= start+32*count <= limit <= 0xff6000
    assert start % 8 == 0
    assert (modulus > 0) == (j < 412)
    if j == 512:
        assert start + 32*count == 0x4bbb70
    for low, high in ((start, start+32*count), (limit, modulus), (step, cursor)):
        packed = low + (high << 32)
        assert (packed & 0xffffffff, packed >> 32) == (low, high)
    previous = limit
    start += 72*capacity
assert start == 0x4d7210
print("823 frame rows, 822 bounded lists, 411 joins, 412 tips")
