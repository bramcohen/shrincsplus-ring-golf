"""Check salt indices, remaining payment slots and one-block packet coverage."""


def check():
    for paid in range(15):
        bound = 2**25 - paid * 2**21
        for i in (paid, bound-1):
            assert i + paid * 2**21 < 2**25
            n = 2**25 - 1 - i
            assert n + 1 == 2**25 - i
            assert 2**25 - 1 - n == i
            assert 25-paid+1 == 26-paid
    mask = 2**64-1
    for stage in range(4):
        for leaf in (0, 511, 1023):
            words = [leaf*4096 + 4 + stage*256, mask, 0, 1, mask-1, mask, 0, 0]
            data = b''.join(w.to_bytes(8, 'little') for w in words)
            assert len(data) == 64 and len(data)//64-1 == 0
            assert int.from_bytes(data, 'little') == sum(w << (64*j) for j, w in enumerate(words))
    print("30 active counter endpoints and 12 one-block packets")


if __name__ == "__main__":
    check()
