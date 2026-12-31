"""Count Direct rear actions shared over K at fixed q,j,b,w."""
from collections import Counter


def row(q, threshold):
    counts = Counter()
    for j in range(q+1):
        for b in range(min(q-j,25)+1):
            for w in range(q-j-b+1):
                active = set()
                for k in range(j,q-b-w+1):
                    a = k-j
                    fine = k<threshold and j+b<6
                    masks = 16 if fine else 1
                    if fine:
                        for d in range(q-k-b-w+1):
                            highRegions = int(w<=12 and d+w>12)+int(w+a>12)
                            counts["high"] += highRegions
                    for s in range(a+1):
                        counts["applications"] += 2*masks
                        counts["scales"] += 2
                        versions = (int(w+s<=12)+int(w+s>12 or q-k-b>12))
                        counts["used"] += versions*masks
                        counts["scalesUsed"] += versions
                        for high in (False,True):
                            if high and w+s<=12 and q-k-b<=12:
                                continue
                            if not high and w+s>12:
                                continue
                            key = (s,high,fine)
                            if key not in active:
                                active.add(key)
                                counts["cached"] += masks
                    counts["peak"] = max(counts["peak"],sum(16 if f else 1 for _,_,f in active))
    return counts


def main():
    assert __debug__
    for threshold in (5,6):
        rows = [row(q,threshold) for q in range(3,29)]
        total = sum(rows,Counter())
        total["peak"] = max(r["peak"] for r in rows)
        saved = 11*total["high"]+total["applications"]-total["cached"]+total["scales"]-total["scalesUsed"]
        print(threshold,sorted(total.items()),saved,74*saved)


if __name__=="__main__":
    main()
