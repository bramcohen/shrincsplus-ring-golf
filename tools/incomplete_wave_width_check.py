"""Check the unrounded length bound before scaling back to 1024 units."""
def check():
    count = 0
    for inner, h in [(False, 10), (False, 11), (True, 10)]:
        start = 512 if inner else 0
        stop = 768 if inner else 512
        s = 2**(h-10)
        for i in range(h):
            for x in range(2**i+1):
                width = 2**(h-i-1)
                covered = set(range((2*x-1)*width, (2*x+1)*width))
                actual = len(covered.intersection(range(start*s, stop*s)))
                edge = x*1024 in (start*2**i, stop*2**i)
                tier = 0 if i <= int(inner) else i+int(edge)
                assert actual <= 1024*s//2**tier
                count += 1
    print(count, "unrounded interval bounds")


if __name__ == "__main__":
    check()
