"""Exercise the scale used to compare both window areas to the tier sum."""
def check():
    count = 0
    for t in range(29, 37):
        for inner in (False, True):
            if inner and t == 36:
                continue
            h = 10 if inner or t >= 35 else 11
            scale = 1 if h == 10 else 2
            units = 256 if inner else 512
            for missing in range(1 if t == 36 else units*scale+1):
                occupied = units*scale-missing
                allowance = (missing+scale-1)//scale
                assert scale*(units-allowance) <= occupied
                assert scale*(units-allowance+1) > occupied
                count += 1
    print(count, "scaled areas")


if __name__ == "__main__":
    check()
