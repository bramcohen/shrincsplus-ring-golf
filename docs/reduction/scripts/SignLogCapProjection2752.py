"""Check stage addresses and zero-coordinate base choices."""
from itertools import product


def check():
    seen = 0
    for p in product(*((0, 1, n-1) for n in (512, 992, 512, 412))):
        for i in (1, 2, 3):
            base = (0,)*i + p[i:]
            def header(q):
                parent = (0, q[2]+512*q[3], q[3], 0)[i]
                return q[i]*4096+4+256*i, parent
            assert header(base) == header(p)
            assert header(p)[0] != 3
            seen += 1
    print(seen, "base address checks")


if __name__ == "__main__":
    check()
