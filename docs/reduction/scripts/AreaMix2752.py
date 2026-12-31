"""Count the 28 lengths and two x choices from AreaBlocks with S = 20."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256


def visits(length, d, width):
    n = 2049-length
    groups = (n+width*d-1)//(width*d)
    regular = sum(min(2048, (j+1)*width*d) for j in range(groups))
    blocks = (n+d-1)//d
    stop = [min(n, (blocks-width*j)*d) for j in range(groups)]
    assert stop[0] == n and 0 < stop[-1] <= width*d
    counts = Counter(sweeps=2*groups, regular=2*regular, aligned=2*sum(stop))
    for g in [length-1, length]:
        cut = [max(0, i-2*(i & -i)-g) for i in range(n)]
        # Every row contributes once for each sweep whose top reaches it.
        for e,c in enumerate(cut):
            mult = sum(e < s for s in stop)
            omitted = sum(r != 0 and cut[r] >= c for r in range(c,e))
            kept = int(e > 0) if not c else g+1+(e & -e).bit_length()
            assert kept+omitted == e-c
            counts['reads'] += mult*(e-c)
            counts['omitted'] += mult*omitted
    return counts


def main():
    assert __debug__
    for mode in ('D8','D16','mixed56','mixed60','short4'):
        total = Counter()
        digest = sha256()
        for length in range(7 if mode in ('mixed60','short4') else 9, 9 if mode == 'short4' else 37):
            d = {'D8':8, 'D16':16}.get(mode, 2 if length <= 8 else 8 if length <= 16 else 16)
            one = visits(length,d,17 if length <= 8 else 20)
            digest.update(f'{length} {d} {sorted(one.items())}\n'.encode())
            for _ in range(2):
                total.update(one)
        print(mode, total, digest.hexdigest())
        if mode == 'D8':
            base = total['regular']
        if mode == 'mixed60':
            assert total['sweeps'] == 1464
        for seconds in (Fraction(10080,base),Fraction(87,10000)):
            regular = seconds*total['regular']
            aligned = seconds*total['aligned']
            saved = Fraction(55,10**6)*total['omitted']
            print(*[float(x) for x in (regular,aligned,saved,aligned-saved,aligned-saved-5040)])


if __name__ == '__main__':
    main()
