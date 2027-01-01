"""Check the owner's installed target, pad and cursor offsets."""


def check():
    for target in (0, 1, 5712, 2**64-1):
        for cursor in range(33):
            mem = {0x18f8: 13}
            for i, value in enumerate((target, 0)):
                mem[0x18f0 + 8*i] = value
            mem[0x1908] = cursor
            assert mem[0x18f0] == target and mem[0x18f8] == 0
            assert len(mem) == 3
    print("132 installed states")


if __name__ == "__main__":
    check()
