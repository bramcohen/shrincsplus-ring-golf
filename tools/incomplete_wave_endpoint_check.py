"""Check which rightmost endpoints can touch a measured segment."""
def check():
    count = 0
    for inner, h in [(False, 10), (False, 11), (True, 10)]:
        low, high = (512, 768) if inner else (0, 2**(h-1))
        for i in range(h):
            width = 2**(h-i-1)
            x = 2**i
            enters = (2*x-1)*width < high and low < (2*x+1)*width
            assert enters == (inner and i == 0)
            count += 1
    print(count, "rightmost endpoints")


if __name__ == "__main__":
    check()
