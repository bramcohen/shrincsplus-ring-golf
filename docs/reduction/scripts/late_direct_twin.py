"""Check an envelope for low-flag carries and exercise the acceptance test."""


def check():
    largest = max(29**2 * 2**(16*n+1) * (2**23)**n * (2**16)**n * 2**4096
                  for n in range(29))
    if largest >= 2**8192:
        raise ArithmeticError(largest.bit_length())
    for c in range(10):
        for x in range(30):
            for y in range(30):
                for weight in range(10):
                    high, low = divmod(weight * (min(c, x) + 128*y), 128)
                    if high != weight*y or low < c and low != weight*x:
                        raise ArithmeticError((c, x, y, weight))
    return largest.bit_length()


if __name__ == "__main__":
    print(check())
