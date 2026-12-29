"""Check the distance to the first successful lower stop."""


def check():
    for name, span in (("ht2", 16703961306), ("ht1", 13814362328), ("ht0", 13910541023)):
        for depth in (8, 9):
            room = 2**36 - (10_000_000 + span + 684*depth + 682)
            assert room > 50_000_000_000
            print(name, depth, room)


if __name__ == "__main__":
    check()
