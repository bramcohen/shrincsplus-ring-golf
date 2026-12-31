"""Check the D1 integer interpolation at every width, load and count."""
from ast import literal_eval
from fractions import Fraction
from math import perm
from pathlib import Path


def check(u, q, c, left, right, prices):
    def den(b):
        return (u-1)**b * perm(b, c)

    def num(b):
        return u**b * prices[b]

    def basis(b):
        return Fraction(u-1, u)**b * perm(b, c)

    def norm(b):
        return prices[b] / basis(b)

    x, y = num(right), den(right)
    value = norm(right)
    if left and c <= left < right:
        x = (right-q)*num(left)*y + (q-left)*x*den(left)
        y = (right-left)*den(left)*y
        value = ((right-q)*norm(left) + (q-left)*value)/(right-left)
    value *= basis(q) * 2**64
    k = -(-value.numerator // value.denominator)
    assert (k-1)*(u**q*y) < 2**64*den(q)*x <= k*(u**q*y)


def main():
    source = Path(__file__).resolve().parents[3]/'src/Uniform2754IncompleteD1AnchorPlan.lean'
    extras = literal_eval(source.read_text().split('def extras')[1].split(':=')[1].split('def plan')[0].strip())
    assert len(extras) == 81
    count = 0
    for index, xs in enumerate(extras):
        u = 16 << (index//27)
        anchors = [*xs, 28]
        prices = {b: (1 << (256-b)) + b**3 for b in anchors}
        for q in range(4, 29):
            left = max((b for b in anchors if b < q), default=0)
            right = min(b for b in anchors if b >= q)
            for c in range(q+1):
                check(u, q, c, left, right, prices)
                count += 1
    print(count, 'class checks')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
