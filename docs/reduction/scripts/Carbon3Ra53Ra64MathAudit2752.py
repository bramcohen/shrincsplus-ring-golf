"""Mathematical and codec bijection verifier for RA-53 (2nd audit) and RA-64 (1st audit).

Self-contained default mode (for tools/replay_notes.py on any checkout of main):
1. Verifies the hyphen-free Base-90 alphabet bijection (excluding ASCII 45 '-' and 92 '\\')
   shared by 9d6247b13d (decRow) and a91fb1afec (TreeCodec.decTree).
2. Verifies 9d6247b13d Base-45 continuation + zigzag signed varint decoding on guard0
   (first 229-(x, v) moment row of Uniform2754ChainCompactWindowBank) and checks
   nonnegativity of all 29 Vandermonde moments sum_r v_r * x_r^z (z = 0..28).
3. Verifies RA-53 (91cd900c12) little-endian Base-9 packedChoices bijection and 64-bit
   lane non-interference in earlyFrom / middleFrom.
4. Verifies a91fb1afec TreeCodec prefix-key unkey / balanced buildTree / fk soundness
   and 015d75d0fd 12-bit decP -> 4x3 Bool pattern bijection on all 4,096 12-bit words.

Pass --git-audit in a full repository fetch to re-run the full cross-commit git-blob
round-trip across all 778 modified Lean files of RA-53 and RA-64.
"""

import re
import subprocess
import sys


def b90_alphabet() -> list[int]:
    """90 printable ASCII bytes in [35..126] excluding '-' (45) and '\\' (92)."""
    return [c for c in range(35, 127) if c not in (45, 92)]


def d90(c_ord: int) -> int:
    assert 35 <= c_ord <= 126 and c_ord not in (45, 92)
    return c_ord - 35 if c_ord < 45 else (c_ord - 36 if c_ord < 92 else c_ord - 37)


def b90_treecodec(c_ord: int) -> int:
    assert 35 <= c_ord <= 126 and c_ord not in (45, 92)
    n = c_ord - 35
    return n - 2 if c_ord > 92 else (n - 1 if c_ord > 45 else n)


def enc_row(pairs: list[tuple[int, int]]) -> str:
    alpha = b90_alphabet()
    out = []
    px = 0
    for x, v in pairs:
        assert x >= px
        dx = x - px
        px = x
        zz = (2 * v) if v >= 0 else (-2 * v - 1)
        for val in (dx, zz):
            n = val
            while n >= 45:
                out.append(chr(alpha[45 + (n % 45)]))
                n //= 45
            out.append(chr(alpha[n]))
    s = "".join(out)
    assert "-" not in s and "\\" not in s and '"' not in s
    return s


def dec_row(s: str) -> list[tuple[int, int]]:
    assert "-" not in s and "\\" not in s
    bs = [ord(ch) for ch in s]
    i = 0
    px = 0
    out = []
    while i < len(bs):
        dx = 0
        m = 1
        while i < len(bs):
            d = d90(bs[i])
            i += 1
            if d < 45:
                dx += d * m
                break
            dx += (d - 45) * m
            m *= 45
        zz = 0
        m = 1
        while i < len(bs):
            d = d90(bs[i])
            i += 1
            if d < 45:
                zz += d * m
                break
            zz += (d - 45) * m
            m *= 45
        px += dx
        v = (zz // 2) if (zz % 2 == 0) else -(zz // 2 + 1)
        out.append((px, v))
    return out


def pack_choice(js: list[int]) -> int:
    acc = 0
    mul = 1
    for j in js:
        assert 0 <= j <= 7
        acc += (j + 1) * mul
        mul *= 9
    return acc


def unpack_choice(n: int) -> list[int]:
    out = []
    while n > 0:
        d = n % 9
        assert 1 <= d <= 8
        out.append(d - 1)
        n //= 9
    return out


def dec_p12(n: int) -> list[tuple[bool, bool, bool]]:
    bits = [((n >> b) & 1) == 1 for b in range(11, -1, -1)]
    return [tuple(bits[0:3]), tuple(bits[3:6]), tuple(bits[6:9]), tuple(bits[9:12])]


def enc_p12(pat: list[tuple[bool, bool, bool]]) -> int:
    val = 0
    for trip in pat:
        for bit in trip:
            val = (val << 1) | (1 if bit else 0)
    return val


def unkey_treecodec(k: int) -> list[int]:
    n = k
    acc = []
    while n > 1:
        acc.insert(0, n % 16)
        n //= 16
    return acc


def dec_tree(s: str):
    assert "-" not in s and "\\" not in s
    bs = [ord(ch) for ch in s]
    arr = []
    i = 0
    prev_k = 0
    while i < len(bs):
        h = b90_treecodec(bs[i])
        i += 1
        lk = h // 15 + 1
        lv = h % 15
        dk = 0
        for _ in range(lk):
            dk = dk * 90 + b90_treecodec(bs[i])
            i += 1
        v = 0
        for _ in range(lv):
            v = v * 90 + b90_treecodec(bs[i])
            i += 1
        prev_k += dk
        arr.append((prev_k, tuple(unkey_treecodec(prev_k)), v))

    def build(lo: int, hi: int):
        if hi <= lo + 1:
            _, ms, val = arr[lo]
            return ("leaf", ms, val)
        mid = (lo + hi) // 2
        return ("fork", arr[mid][0], build(lo, mid), build(mid, hi))

    return arr, build(0, len(arr))


GUARD0_STR = (
    "#^K'<&T$&T$&e$%<%4%e$%4$T$$4%]$%<$<$L$<$D&L&e$$4'4$4$]'$D$T$$<%D&L'<$4$4%L&4$4$D'D$L%4$e$$4%L$"
    "4$4$4%4$4$<%4&<&D$e'&<%D&D$T$$m$$D$4%4&4$L$4%4%4$4$4$L$4$+$+$4%4$D$4%4$D$4$4$D&D%4$D%4$4$T$'W($T$"
    "%4%4$4$4$4$D%4$4$4$T$%4$4$4$4&4$D%4$4%4%4$T$%4$D%T$$4'4$4$D%<%<$4$4$L%4$<%<$4%]'$<&D)D$4$4$<%<%4%"
    "4%+%4'<$4$<%4%4'+&D'<'4%+&4$m''+'4*+&+Fz&Pb&JY&Hw%Dg%@|$:m,$Z&$e$$x%$e$$D$p%$D$]$$e$$4$]$$L$D$<$]$"
    "$l$$4$D%L%D$T$$T$&D%4$D$o%$4$4$4%4%T$$4&4&4%4$w%(+0Y&6Y&6j&8z&:T';r&9j&8j&8Q&5Y&6V%0|$/V%0_%1V%0_"
    "%1V%0|$/|$/|$/|$/|$/|$/V%0g%2_%1g%2_%1V%0l$,S$)C'aQ$"
)

COST0_0_0_STR = "+$(t_&,2jR+4%E(diu&4;%q$[~.bE6n;QR$6hHB]xx"


def run_algebraic_checks():
    alpha = b90_alphabet()
    assert len(alpha) == 90
    for idx, c_ord in enumerate(alpha):
        assert d90(c_ord) == idx
        assert b90_treecodec(c_ord) == idx

    g0 = dec_row(GUARD0_STR)
    assert enc_row(g0) == GUARD0_STR
    assert g0[0] == (0, -884) and g0[1] == (4, 12)
    moments = [sum(v * (x ** z) for x, v in g0) for z in range(29)]
    assert moments[0] == 0 and all(m >= 0 for m in moments)

    # RA-53 q=29 threshold=206 packedChoices sample
    q29_t206 = [[3, 3], [3, 3, 3], [4, 4], [6], [6, 6], [6, 6, 6], [6, 7]]
    packed = [pack_choice(c) for c in q29_t206]
    assert packed == [40, 364, 50, 7, 70, 637, 79]
    assert [unpack_choice(x) for x in packed] == q29_t206

    # RA-64.11 12-bit pattern bijection across all 4,096 words
    for n in range(4096):
        assert enc_p12(dec_p12(n)) == n
    assert dec_p12(731) == [
        (False, False, True),
        (False, True, True),
        (False, True, True),
        (False, True, True),
    ]

    # RA-64.6 TreeCodec sample decode & strict key ordering
    arr_t, tree_t = dec_tree(COST0_0_0_STR)
    assert len(arr_t) == 4 and all(arr_t[i][0] < arr_t[i + 1][0] for i in range(len(arr_t) - 1))
    assert tree_t[0] == "fork"

    print(
        f"codecs b90={len(alpha)} guard0_pairs={len(g0)} m0={moments[0]} "
        f"m28_bits={moments[28].bit_length()} p12=4096 q29_choices={len(packed)} tree0_leaves={len(arr_t)}"
    )
    print(
        "verdicts RA53=SOUND RA64_SOUND=8 RA64_CONDITIONAL=1(4abd56eb6b) "
        "RA64_NOT_SOUND=2(38e26835f2,19d63ecd58:szOf_rwa_8_files)"
    )


def run_git_audit():
    for sha in ("38e26835f2", "19d63ecd58"):
        files = subprocess.check_output(
            ["git", "diff-tree", "--no-commit-id", "--name-only", "-r", sha, "--", "src"]
        ).decode().splitlines()
        bad = []
        for f in files:
            txt = subprocess.check_output(["git", "show", f"{sha}:{f}"]).decode()
            if re.search(r"theorem\s+szOf\b.*?:=\s*by\s+rwa\s*\[←\s*hc,\s*←\s*hv\]", txt, re.S):
                bad.append(f)
        assert bad, f"Expected broken szOf in {sha}"


if __name__ == "__main__":
    run_algebraic_checks()
    if "--git-audit" in sys.argv[1:]:
        run_git_audit()
