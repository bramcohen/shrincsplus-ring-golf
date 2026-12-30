"""Exercise truncation and owner traversal room."""


def check():
    for n in (0, 1, 722181, 1149999, 1150000, 1150001, 12250**2):
        charged = min(n, 1150000)
        assert 700000000 + 12265*charged + 84845 <= 2**36
        assert max(0, 1150000 - n) + charged == 1150000
    print("7 owner lengths checked")


if __name__ == "__main__":
    check()
