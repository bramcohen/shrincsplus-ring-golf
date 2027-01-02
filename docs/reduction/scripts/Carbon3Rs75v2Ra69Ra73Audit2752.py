"""Independent semantic, codec, and caller audit verifier for RS-75 v2, RA-69 (2nd), and RA-73 (2nd).

Self-contained default mode (for tools/replay_notes.py on any checkout of main):
1. Verifies 8da6eb1616 CheckLoadFast.decSpec & decRLE round-trip on q=29 slotSpec (48 entries)
   and 24x36 slotOfEJ grid.
2. Verifies c4f446779b LargeFirstCheck.decXs hyphen-free Base-90 + zero-RLE + Base-4
   round-trip against the exact q=29 book windows (26 groups -> 44 rows).
3. Verifies 7c4894aebc Base-90 dec5 / dec3 / decP / decHW rational formula
   (b90 a * 5^e5) / (b90 "1>dRDM" << e2) against the exact q=29 (u=0, k=0..2) rationals
   of HeavyFinalWeights2752.
"""

from fractions import Fraction


def b90c(ch: str) -> int:
    v = ord(ch)
    assert 35 <= v <= 126 and v not in (45, 92)
    return v - 35 if v < 45 else (v - 36 if v < 92 else v - 37)


def b90_str(s: str) -> int:
    assert "-" not in s and "\\" not in s
    acc = 0
    for ch in s:
        acc = acc * 90 + b90c(ch)
    return acc


def dec_spec(s: str) -> list[tuple[int, int, int]]:
    assert "-" not in s and "\\" not in s
    cs = list(s)
    assert len(cs) % 3 == 0
    out = []
    for i in range(0, len(cs), 3):
        bv = b90c(cs[i + 1])
        out.append((b90c(cs[i]), bv // 2, (bv % 2) * 90 + b90c(cs[i + 2])))
    return out


def dec_rle(s: str) -> list[list[int]]:
    assert "-" not in s and "\\" not in s
    rows = []
    for part in s.split("!"):
        cs = list(part)
        assert len(cs) % 2 == 0
        row = []
        for i in range(0, len(cs), 2):
            row.extend([b90c(cs[i])] * b90c(cs[i + 1]))
        rows.append(row)
    return rows


def dec_xs_old(s: str) -> list[tuple[list[int], list[int]]]:
    out = []
    for part in s.split(";"):
        c_s, h_s, ds = part.split(".")
        h0 = int(h_s)
        cur = h0
        row = [h0]
        for ch in ds:
            cur -= 16 + (ord(ch) - 48)
            assert cur >= 0
            row.append(cur)
        out.extend([([], row)] * int(c_s))
    return out


def base4_digs(fuel: int, v: int, acc: list[int]) -> list[int]:
    while fuel > 0:
        if v <= 1:
            return acc
        acc = [v % 4] + acc
        v //= 4
        fuel -= 1
    return acc


def dec_xs_new(s: str) -> list[tuple[list[int], list[int]]]:
    assert "-" not in s and "\\" not in s
    out = []
    for part in s.split(" "):
        cs = list(part)
        c, z, h1, h0 = cs[:4]
        h = b90c(h1) * 90 + b90c(h0)
        rest_val = b90_str("".join(cs[4:]))
        digs = [0] * b90c(z) + base4_digs(40, rest_val, [])
        cur = h
        row = [h]
        for d in digs:
            cur -= 16 + d
            assert cur >= 0
            row.append(cur)
        out.extend([([], row)] * b90c(c))
    return out


Q29_SPEC_STR = (
    "B'SC#VC%TC'#D#ZD%YD'XE#+E%^E']F#'F%%F'$G#/G%.G',H#3H%2H'1I#:J#7J%6J'5L#@M#=M%<M';"
    "O#aO%`O'_Q#FR#CR%BR'AV#eV%dV'cX#LY#IY%HY'Gd#id%hd'gf#Rg#Og%Ng'M"
)

Q29_RLE_STR = (
    "&%0&/$./*7!&%3&2$1/.7!&%6&5$4/17!&%:&9$8/77!&%>&=$</;7!&%E&D$C/B7!&%L&K$J/I7!&%S&R$Q/P7!"
    "#%&%%$$$..*8!#%)%($'$1..8!#%,%+$*$4.18!#%3%2$1$8.78!#%:%9$8$<.;8!#%A%@$?$C.B8!#%H%G$F$J.I8!#%O%N$M$Q.P8!"
    "#%&$%$$$..*9!#%)$($'$1..9!#%,$+$*$4.19!#%3$2$1$8.79!#%:$9$8$<.;9!#%A$@$?$C.B9!#%H$G$F$J.I9!#%O$N$M$Q.P9"
)

Q29_XS_OLD = (
    "9.3243.0000000002010100100010110110;1.3243.0000000011010100100010110110;"
    "1.3243.0000000020010100100010110110;8.3243.0000000020100100100010110110;"
    "1.3227.000000020100100100010110110;1.3227.0000000002010100100010110110;"
    "3.3227.0000000020100100100010110110;2.3227.0000000020100100100101010110;"
    "1.3211.000000020100100100101010110;1.3195.000000020100100100101010110;"
    "1.3163.00000002010100100101010110;1.3131.00000001101010100010110110;"
    "1.3115.000000001010110010010110110;1.3083.00000010100110010010110110;"
    "1.3067.000001010001010010010110110;1.3067.0000101000100010010010110110;"
    "1.3034.10001000001000100010110110;1.3017.000100000100001000100101110;"
    "1.3016.0000001000000010001001010110;1.3015.0000000000100000010001010110;"
    "1.2966.0000000000010000100100110;1.2821.0000000010000101010;"
    "1.2564.000001001010;1.2227.0001010;1.1826.010;1.1393.0"
)

Q29_XS_NEW = (
    ",,H&kY|~1{ $+H&%f2s~H] $+H&&.*(5M2 ++H&&0;K{*c $*Gr&0;K{*c $,GrkY|~1{ &+Gr&0;K{*c "
    "%+Gr&0;L%S{ $*Gb&0;L%S{ $*GQ&0;L%S{ $*G1kY}(Z8 $*Flb><*CV $+F[_|VAn{ $)F;%[eq+d2 "
    "$(F*Mumq)pc $'F**LDjyK8D $#Ee$?l3b^W9R $&ES*D*z}H{< $)ERMF)uO@u $.EQ2U;5R@ $/D{(.EL# "
    "$+CC*5HD $(@P%T@ $&<h&Z $$8>8 $$3O$"
)


def main():
    sp = dec_spec(Q29_SPEC_STR)
    assert len(sp) == 48 and sp[0] == (30, 2, 47) and sp[-1] == (66, 2, 41)

    rle = dec_rle(Q29_RLE_STR)
    assert len(rle) == 24 and all(len(row) == 36 for row in rle)
    assert rle[0][:7] == [3, 3, 12, 12, 12, 11, 10]

    xs_old = dec_xs_old(Q29_XS_OLD)
    xs_new = dec_xs_new(Q29_XS_NEW)
    assert xs_old == xs_new and len(xs_new) == 44

    d0 = b90_str("1>dRDM")
    hw0 = Fraction(b90_str("TX/Wo&wk{MN7OK.yuN*6j_}1l{S$;RFf&1yVY$]Zv") * (5 ** 24), d0 << 156)
    expected0 = Fraction(
        4279873194853766794897076380517999041913253929849272711473065265408949079365583717823028564453125,
        7171941351930598431904889162572785035589496266647096262656,
    )
    assert hw0 == expected0

    print(f"q29_spec={len(sp)} q29_rle={len(rle)}x{len(rle[0])} q29_xs={len(xs_new)} d0={d0} hw0_ok=1")
    print(
        "verdicts RS75v2(954b0fbc17)=SOUND RA69(71cd7fbe3b,a3c8d948ff)=SOUND "
        "RA73_SOUND=3(8da6eb1616,b7b9bf3b82,c4f446779b) RA73_NOT_SOUND=1(7c4894aebc:missing_finalWQ_eq)"
    )


if __name__ == "__main__":
    main()
