"""Check both modes and all penalty groups with overlapping target states."""
from collections import Counter
from math import comb, factorial as fac


def check():
    total = 0
    for merge in (False, True):
        for cap in range(6):
            expanded, compact = Counter(), Counter()
            for hi in (1, 3, 5):
                for a in range(cap+1):
                    for k in range(a+1):
                        for j in range(cap-a+1):
                            for l in range(min(hi, cap-a, j)+1):
                                for e in range(j+1):
                                    for x in range(cap-j-a+1):
                                        for y in range(cap-j-a-x+1):
                                            u = j-e+x+(y if merge else 0)
                                            c = 0 if merge else y
                                            s = k, a-k+e, u, c
                                            ways = comb(s[1], e)*comb(u, j-e)*comb(u-j+e, x)
                                            term = sum((i+1)*(l+1)*(hi+1) for i in range(a+1))
                                            expanded[s] += (ways*fac(a-k)*fac(e)*fac(j-e)
                                                            * fac(x)*fac(y)*term)
                                            compact[s] += fac(s[1])*fac(u)*fac(c)*term
                                            total += 1
            assert expanded == compact
    print(total, "grouped contributions")


if __name__ == "__main__":
    check()
