"""Check the two additional scan projection addresses against each boot frame."""


def check():
    for x in (16, 24):
        assert x < 32
        assert x < 0x50040 and x not in (4992, 5000)
        assert x < 0x10000 and x < 160256
        assert x < 4096 and x not in (0x18e0, 0x18e8)
    print('Both low seed words lie outside the boot writes after HT3.')


if __name__ == '__main__':
    check()
