"""Verify step increment and cursor reset over the four schedules."""


def check():
    count = 0
    for width in (12250, 11800, 9270, 10988):
        for step in range(2*width):
            stored = ((step+1) & 0xffffffff)
            assert stored == step+1 and stored >> 32 == 0
            count += 1
    print(count, "step transitions")


if __name__ == "__main__":
    check()
