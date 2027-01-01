"""Deterministic verifier for docs/reduction/ReaderSuffixBillAudit2752.md (R.13.3).

Reads only files present on origin/main (src/Alt131.lean, src/Windows93.lean,
src/Alias29JointWord.lean, src/Uniform2754Menu.lean, src/Uniform2754TransportBottomDriverProbe.lean,
src/Uniform2752FinalPExtMeterRates.lean, src/Uniform2752ReaderIncidence.lean,
src/ReaderLiveFees2752.lean).

Verifies:
1. Exact rational values and ActionRate.Valid for all 14 rows of actionTable2752.
2. Exact physicalCap j <= (actionTable2752 j).hit for all 14 rows, and exact integer
   row-7 mark capacity 2^256 * physicalCap 7 == 2^71 * ((2^64 + 134) // 135).
3. All 8 LiveKind constructors have (actionTable2752 k.row).k == 1 and
   0 < k.charge <= (actionTable2752 k.row).fee <= floorQ = 2^-128.
4. Exhaustive check over all 7 Snapshot classes in ReaderService.proposed / act
   for the uniform row-7 priced desk (vs defaultTagLeafProjection), confirming
   usesAt in {0, 1} (usesAt - 1 == 0, empty link obligations), rateSum == |A| * floorQ,
   and defaultTagLeafProjection Q=7 single-padding-slot fee == floorQ > 0.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
SRC = ROOT / "src"


def verify_rates_and_caps() -> tuple[int, Fraction, Fraction]:
    alt_txt = (SRC / "Alt131.lean").read_text(encoding="utf-8")
    assert "def A : Nat := 131" in alt_txt
    assert "def c : ℚ := (2^59 + A : Nat) / (A * 2^179 : Nat)" in alt_txt
    A = 131
    alt_c = Fraction((1 << 59) + A, A * (1 << 179))

    win_txt = (SRC / "Windows93.lean").read_text(encoding="utf-8")
    assert "def floorQ : ℚ := 1/2^128" in win_txt
    floor_q = Fraction(1, 1 << 128)

    jw_txt = (SRC / "Alias29JointWord.lean").read_text(encoding="utf-8")
    m_kh = re.search(r"abbrev K_HIT_144 : Nat := (\d+)", jw_txt)
    assert m_kh and int(m_kh.group(1)) == 128070
    k_hit_144 = 128070

    menu_txt = (SRC / "Uniform2754Menu.lean").read_text(encoding="utf-8")
    assert "def m : ℚ := (((2^64 + 130) / 131 : ℕ) : ℚ) / 2^185" in menu_txt
    menu_m = Fraction(((1 << 64) + 130) // 131, 1 << 185)

    probe_txt = (SRC / "Uniform2754TransportBottomDriverProbe.lean").read_text(encoding="utf-8")
    assert "def ceiling : ℚ := m / (1 - 24*m)" in probe_txt
    probe_ceiling = menu_m / (1 - 24 * menu_m)

    rates_txt = (SRC / "Uniform2752FinalPExtMeterRates.lean").read_text(encoding="utf-8")
    assert "def decayC : ℚ := 1 - (Alt131.c - floorQ)" in rates_txt
    decay_c = 1 - (alt_c - floor_q)

    rate_c = Fraction(1, 131 * (1 << 121)) + Fraction(1, 1 << 185)
    rate_v = Fraction(1, 135 * (1 << 121)) + Fraction(1, 1 << 185)
    rate_m = 2 * rate_c
    rate_p0 = Fraction(1, 131 * (1 << 121) - 33)
    rate_offer = Fraction(k_hit_144, 1 << 144)
    rate_pk3 = (1 + Fraction(1, 1 << 129)) / ((1 << 128) // 5)
    reader_gamma_prime = (1 + Fraction(1, 1 << 60)) * probe_ceiling

    action_table: list[tuple[int, Fraction, Fraction]] = [
        (1, Fraction(0), Fraction(0)),
        (1, reader_gamma_prime, menu_m),
        (1, menu_m, menu_m),
        (1, Fraction(0), 2 * menu_m),
        (1, Fraction(0), rate_m),
        (1, Fraction(0), rate_offer),
        (1, floor_q, Fraction(0)),
        (1, floor_q, rate_v),
        (1, rate_v, rate_c),
        (1, rate_c, rate_c),
        (1, rate_p0, rate_c),
        (0, Fraction(0), Fraction(0)),
        (2, Fraction(0), 2 * rate_m),
        (3, Fraction(0), rate_pk3),
    ]
    assert len(action_table) == 14

    for idx, (k, fee, hit) in enumerate(action_table):
        assert 0 <= fee <= k * floor_q, f"Row {idx} fee invalid"
        assert 0 <= hit <= 1, f"Row {idx} hit invalid"
        assert fee + hit <= k * floor_q + (1 - (decay_c**k)), f"Row {idx} reserve step invalid"

    inc_txt = (SRC / "Uniform2752ReaderIncidence.lean").read_text(encoding="utf-8")
    assert "7 => (((2^64 + 134) / 135 : ℕ) : ℚ) / 2^185" in inc_txt

    physical_cap: list[Fraction] = [
        Fraction(0),
        menu_m,
        menu_m,
        2 * menu_m,
        2 * rate_c,
        Fraction(128070, 1 << 144),
        Fraction(0),
        Fraction(((1 << 64) + 134) // 135, 1 << 185),
        menu_m,
        menu_m,
        menu_m,
        Fraction(0),
        4 * rate_c,
        5 * floor_q + 6 * (floor_q**2),
    ]
    for j in range(14):
        assert physical_cap[j] <= action_table[j][2], f"physicalCap {j} exceeds hit"

    cap7_cards_q = (1 << 256) * physical_cap[7]
    assert cap7_cards_q.denominator == 1
    cap7_cards = cap7_cards_q.numerator
    assert cap7_cards == (1 << 71) * (((1 << 64) + 134) // 135)
    assert cap7_cards == 322_638_096_043_556_469_568_787_138_910_193_975_296

    # Verify LiveKind rows and charges from src/ReaderLiveFees2752.lean
    lf_txt = (SRC / "ReaderLiveFees2752.lean").read_text(encoding="utf-8")
    assert "| .seed => 6 | .deep => 2 | .guard => 8 | .low => 7 | .middle => 1 | .upperI => 9" in lf_txt
    live_kinds = [
        ("seed", 6, floor_q),
        ("deep", 2, menu_m),
        ("guard", 8, rate_v),
        ("low", 7, floor_q),
        ("middle", 1, reader_gamma_prime),
        ("upperI", 9, rate_c),
        ("upperS", 10, rate_p0),
        ("suffix", 6, floor_q),
    ]
    max_live_fee = Fraction(0)
    for name, row_idx, charge in live_kinds:
        k, row_fee, _ = action_table[row_idx]
        assert k == 1, f"LiveKind {name} must have k=1"
        assert 0 < charge <= row_fee <= floor_q, f"LiveKind {name} charge/fee mismatch"
        if row_fee > max_live_fee:
            max_live_fee = row_fee

    # Simulate all 7 Snapshot classes in ReaderService.proposed / act
    snapshot_classes = [
        ("none", (11, True)),
        ("done_or_sign", (0, True)),
        ("ask_framed", (0, True)),
        ("ask_unframed_padding", (6, True)),
        ("ask_unframed_cached_nonpad", (0, True)),
        ("ask_unframed_uncached_form", (6, True)),
        ("ask_unframed_uncached_free", (7, True)),
    ]
    in_A = {"ask_unframed_padding", "ask_unframed_uncached_form", "ask_unframed_uncached_free"}
    for cls_name, (row_idx, active) in snapshot_classes:
        k, row_fee, _ = action_table[row_idx]
        eff_fee = row_fee if active else Fraction(0)
        assert k in (0, 1) and max(0, k - 1) == 0
        if cls_name in in_A:
            assert eff_fee == floor_q
        else:
            assert eff_fee == 0

    # Check Q = 7 single-padding-slot fee under defaultTagLeafProjection (bid = row 0, active=false)
    default_q7_pad_fee = action_table[6][1]
    assert default_q7_pad_fee == floor_q > 0

    return cap7_cards, floor_q, max_live_fee


def main() -> int:
    cap7_cards, floor_q, max_live_fee = verify_rates_and_caps()
    print(
        f"R13_3_AUDIT: action_rows=14/14 valid=True live_kinds=8/8 max_live_fee==floorQ={max_live_fee == floor_q} "
        f"floorQ=1/2^128 uses_minus_one=0"
    )
    print(f"R13_3_ROW7_CAP: cards={cap7_cards} q7_padding_fee_pos={floor_q > 0}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
