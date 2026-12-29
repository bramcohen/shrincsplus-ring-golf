"""Account separately for traversal and callback cost."""


def check():
    for n in range(1, 257):
        for side in (False, True):
            for steps in range(14):
                work = n*19
                left = work-19
                assert 1+steps+5+left <= work
                pair = (n, 0) if side else (0, n)
                assert pair[int(side)] == 0
                assert left == (n-1)*19
    print("7168 traversal cases")


if __name__ == "__main__":
    check()
