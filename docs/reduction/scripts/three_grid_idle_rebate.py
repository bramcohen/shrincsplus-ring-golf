"""First-alias exclusion for a different owner with no retained events."""
from fractions import Fraction as Q


def idle_cap(cut=28):
    def sites(n):
        return (n+2048)//2049

    cap = Q(1)
    for v in range(7, cut):
        lower = (16 << v)//2049 - sites(1 << v)
        earlier = sum(2*sites(16 << i)*sites(1 << (v-i)) for i in range(7, v-9))
        cap -= Q(3*max(0, lower-earlier), 30 << v)
    if cut==28:
        assert cap == Q(1324368767, 1342177280)
    return cap


if __name__ == '__main__':
    q = idle_cap()
    print('idle cap', q, float(q))
    assert (Q(42,128)+Q(14**2,128*256))/q**2 < Q(1,2)
