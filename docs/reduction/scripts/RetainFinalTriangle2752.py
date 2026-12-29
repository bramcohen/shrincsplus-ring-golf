"""Count last-price positions per (load, k, x) before and after the support bound."""


def main():
    for q in (6, 7, 8, 12, 19, 20, 28):
        floor = 2 if q <= 7 else 1 if q <= 19 else 0
        square = kept = old = 0
        for k in range(q+1):
            for x in range(q-k+1):
                n = q-k-max(x, floor)
                count = (n+1)*(n+2)//2 if n >= 0 else 0
                source = {(j % (q+1), j // (q+1)) for j in range((q+1)**2)
                          if k + j % (q+1) + j // (q+1) + max(x, floor) <= q}
                assert len(source) == count
                assert source == {(e, l) for l in range(n+1) for e in range(n-l+1)}
                old += (q-k-x+1)*(q-k-x+2)//2
                square += (q+1)**2
                kept += count
        print(q, square, old, kept)


if __name__ == "__main__":
    main()
