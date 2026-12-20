"""Check the shape deduction for every slot and used-label count."""
def check():
    count = 0
    for b in (28, 32):
        for i in range(1, 5):
            for inner in (False, True):
                if inner and i == 4:
                    continue
                for used in range(29):
                    t = b+i
                    last = 7 if inner else (8 if t <= 34 else min(7, 9-i+(used <= 10)+(used <= 5)))
                    grant = 512//2**last
                    for allowance in range((256 if inner else 512)+1):
                        units = 256 if inner else 512
                        generic = units-allowance-28*grant-used*max(0, 2**i-grant)
                        if inner:
                            shape = 256-allowance-112-(4*used if i == 3 else 0)
                        else:
                            shape = 512-28*grant-used*max(0, 2**i-grant)-allowance
                        assert generic == shape
                        count += 1
    print(count, "shape deductions")


if __name__ == "__main__":
    check()
