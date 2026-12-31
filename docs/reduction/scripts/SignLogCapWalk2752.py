"""Check path accounting with slack in each recursive step."""


def check():
    cases = 0
    for n in range(1, 65):
        for spent in (0, 1, 1024):
            for rest in (0, 77, 2**32):
                for slack in (0, 37):
                    left = spent + rest + slack
                    assert spent + 12244 + rest + 12244*(n-1) <= left + 12244*n
                    cases += 1
    print(cases, "telescoping budgets")


if __name__ == "__main__":
    check()
