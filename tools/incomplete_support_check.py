"""Check reflected support and the first-position multiplier."""
from fractions import Fraction

count = 0
for u in (16, 32, 64):
    for t in range(1, 35):
        for i in range(11):
            width = u << (t+i)
            if width < 2048:
                assert width <= 1024
                for sibling in range(u << t):
                    for x in range((1 << i)+1):
                        offset = 1024+x
                        right = (sibling << i) + offset
                        left = ((sibling+1) << i) - 1 - offset
                        assert right % 2049 >= width and left % 2049 >= width
                        count += 2
            else:
                bits = 1 << (t+i)
                hits = (width+2048)//2049 - bits//2049
                scale = max(1, Fraction(2048*hits, bits*(u-1)))
                assert Fraction(hits, bits*(u-1)) <= scale/2048
print(count, 'excluded alternate positions')
