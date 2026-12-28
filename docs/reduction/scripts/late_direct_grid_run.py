"""Check factor sizes in each positive shared block."""


def maxima():
    peaks = {13: 0, 5: 0}
    for width in (16, 32, 64):
        for b in range(1, 11):
            u = width if b == 1 else 16
            den = (4096*(u-1) if b <= 2 else 8192*(u-1) if b == 3 else
                   131072*(u-1) if b == 4 else 4096)
            old = u if b <= 2 else 2*u-1 if b == 3 else 32*u-31 if b == 4 else 1
            bits = 13 if b <= 4 else 5
            peak = max(1+8*(den//2048), 1+2*old)
            if peak >= 2**bits:
                raise ArithmeticError((width, b, peak))
            peaks[bits] = max(peak, peaks[bits])
    return peaks


if __name__ == "__main__":
    print(maxima())
