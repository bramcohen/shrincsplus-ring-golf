"""Check FIFO order, limb separation and the last legal append."""


def check():
    head, cursor = 0x1000, 0x2000
    mem = {head: 0, cursor: 0}
    tail = head
    for n in range(257):
        before = mem.copy()
        q = head
        for i in range(n):
            p = mem[q]
            assert (mem[p], mem[p+8]) == (i % 3, i // 3)
            mem[cursor] = p+28
            q = mem[cursor]
        assert q == tail and mem[q] == 0
        assert all(mem[k] == value for k, value in before.items() if k != cursor)
        if n < 256:
            ptr = 0x4000 + 32*n
            mem[ptr], mem[ptr+8], mem[ptr+28] = n % 3, n // 3, 0
            mem[tail] = ptr
            tail = ptr+28
    print("257 bucket lengths and 32896 partner reads")


if __name__ == "__main__":
    check()
