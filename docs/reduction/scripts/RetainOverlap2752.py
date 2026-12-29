"""Compare the overlap interval and precision choice with the three original branches."""


def original(q, p, y, s):
    for r in range(q+1):
        for a in range(r, min(q, p)+1):
            e = p-a+s+r
            for h in range(a+1):
                if r <= h and h-r <= y and y-(h-r) <= e:
                    for big, allowed in ((False, a <= 12 and e <= 12),
                                         (True, a > 12), (True, a <= 12 and e > 12)):
                        if allowed:
                            yield r, a, h, big


def interval(q, p, y, s):
    for r in range(min(q, p)+1):
        for a in range(r, min(q, p)+1):
            e = p-a+s+r
            for h in range(r+max(0, y-e), min(a, y+r)+1):
                yield r, a, h, max(a, e) > 12


def main():
    for q in (6, 12, 19, 28):
        count = terms = 0
        for p in range(q+1):
            for s in sorted({0, (q-p)//2, q-p}):
                for y in sorted({0, (p+s)//2, p+s, p+s+1}):
                    active = list(interval(q, p, y, s))
                    assert active == list(original(q, p, y, s))
                    count += 1
                    terms += len(active)
        print(q, count, count*3*(q+1)**2*(q+2)//2, terms)


if __name__ == "__main__":
    main()
