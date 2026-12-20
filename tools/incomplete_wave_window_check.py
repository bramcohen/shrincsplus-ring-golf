"""Check horizon scaling and the cap allowance in units of 1/1024."""
def check():
    count = 0
    for t in range(29, 37):
        for inner in (False, True):
            if inner and t in (32, 36):
                continue
            scale = 2 if not inner and t <= 34 else 1
            units = 256 if inner else 512
            width = scale*units
            for bound in range(1 if t == 36 else width+1):
                allowance = (bound+scale-1)//scale
                assert width-bound >= scale*(units-allowance)
                count += 1
    print(count, "window allowances")


if __name__ == "__main__":
    check()
