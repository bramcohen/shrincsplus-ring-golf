"""Count weighted, mixed-mask and reused coarse products for the direct bill."""
from collections import Counter
from math import comb


def run():
    counts = Counter()
    for q in range(3,29):
        for k in range(q+1):
            N = q-k
            for p in range(N+1):
                for s in range(k+1):
                    # If w+s>12 only late survives. Otherwise one or two regions.
                    for w in range(p+1):
                        d = p-w
                        counts['base'] += 1 + int(w+s<=12 and d<=12<p)
                    counts['transform'] += k-s+1
                if k<5:
                    counts['frontMix'] += 15*(k+1)**2*(1+int(q>=13))
                    counts['frontPascal'] += 3*(k+1)**2*(p+1)
                    counts['frontDigits'] += 3*(k+1)**2*comb(p+2,2)
                for j in range(k+1):
                    a = k-j
                    for b in range(min(q-k-p,25)+1):
                        h = j+b
                        if k>=5 or h>=6:
                            counts['coarseEnd'] += 3
                            continue
                        for w in range(p+1):
                            d = p-w
                            early = int(w<=12 and d<=12<p)
                            regions = int(w<=12)+early+int(w+a>12)
                            counts['weightedFront'] += regions*(k+1)
                            counts['maskFront'] += regions*15
                            counts['fineEnd'] += regions
                        # Here p is also the largest possible w for this (k,j,b,p).
                        w = p
                        for s in range(a+1):
                            copies = 1+int(w+s<=12 and q-k-b>12)
                            counts['weightedRear'] += copies*(h+1)
                            counts['maskRear'] += copies*16
                            counts['rearScale'] += copies
                        # For each j,b,w compute the ticket mixture just once at k=j.
                        if k == j:
                            for s in range(min(4-j,q-j-b-w)+1):
                                copies = 1+int(w+s<=12 and q-j-b>12)
                                counts['rearMix'] += 16*(h+1)*copies
    for key in sorted(counts):
        print(key,counts[key])


if __name__ == "__main__":
    run()
