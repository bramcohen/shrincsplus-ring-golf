"""Independent integer checks for the reader inputs at 2752 bytes."""
from fractions import Fraction as F
from math import comb


def tiny(e):
    return F(1, 1 << e)


def check(name, lists, slots, pairs, modulus, old, new, exponent, join, cap):
    # lists contains (number of lists, width, calls per output).
    assert sum(n*w*c for n, w, c in lists) == slots <= 105160
    assert sum(n*comb(w, 2) for n, w, c in lists) == pairs < 2**28
    assert lists[0] == (2, old, 1)
    # Upper round at 192 bits after each multiplication, independently
    # of any particular implementation of binary powering.
    scale = 1 << 192
    base = scale + (scale + modulus - 1)//modulus + (1 << 72)
    low = acc = scale
    for i in range(1, new + 1):
        acc = (acc*base + scale - 1)//scale
        low = low*(base-1)//scale
        if i == old:
            assert (2*modulus*low << (exponent+1)) > scale << 257
            assert (2*modulus*acc << exponent) < scale << 257
    assert (2*modulus*acc << cap) < scale << 257
    if name.startswith("HT"):
        assert slots*512*tiny(120) < tiny(93)
        assert 255*1023*tiny(join+10) + tiny(cap) + tiny(87) < tiny(join-8)
        assert pairs*tiny(119) < tiny(86)
    else:
        assert sum(2**d*tiny(e) for d, e in enumerate(join)) <= 39*tiny(46)
        assert pairs*tiny(119) + tiny(cap) < tiny(80)
    print(name, slots, pairs, "PASS")


def levels(widths):
    return [(2**d, w, 1) for d, w in enumerate(widths, 1)]


def main():
    check("HT0", levels([10611,2430,1214,448,293,129,74,64,8]),
          95406,134653466,124,10611,11800,126,41,112)
    check("HT1", levels([9270,2283,1185,627,344,140,81]) +
          [(240,69,1),(496,9,1),(992,3,2)],
          104496,108604602,78,9270,9270,79,46,79)
    check("HT2", levels([10988,2482,1237,458,293,135,105,64]) + [(512,8,2)],
          105160,144008104,90,10988,10988,74,52,74)
    for n, tail, half, exps, slots, pairs in [
            (16,[616],25,[44],56890,112897970),
            (32,[162,274],17,[46,49],63258,111270690),
            (64,[162,77,211],15,[46,47,49],82234,111633538)]:
        assert half <= 5**2 and tail[-1] <= half**2
        lists = levels([9667,2319,1183] + tail) + [(16*n,half,1),(32*n,5,1)]
        check(f"owner{n}", lists,slots,pairs,128,9667,12250,140,[46]*3+exps,111)
    for b in range(992):
        for d in range(412):
            a1, b3 = int(b >= 960), int(d >= 312)
            ht1 = b + (32 if a1 else 1024)
            ht3 = d + (100 if b3 else 512)
            turns = [ht3.bit_length()-3, 8, ht1.bit_length()-2, 8, 4+a1+b3]
            assert turns == [7-b3, 8, 9-a1, 8, 4+a1+b3]
            assert sum(turns) == 36
    assert [0x70000+24*i for i in (139,140,143,144,180)] == [
        0x70d08,0x70d20,0x70d68,0x70d80,0x710e0]


if __name__ == "__main__":
    main()
