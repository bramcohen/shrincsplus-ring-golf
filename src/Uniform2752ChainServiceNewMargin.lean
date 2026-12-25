import Uniform2752ChainServiceNewCap
import Alias29SearchRates
set_option autoImplicit false

/-! 2,752 port of `Uniform2754ChainServiceNewMargin`, parametric.

2,753 original: `invoice i = Low_i.bill.R`; `paid i` (from `Low_i.price`); `lowBase i : invoice i / S <= 160`
(`baseCap` + `decide +kernel`); `margin i : invoice i / S + 1/2^24 <= Sr (i+1) * R ^ fee i` with
`Sr (i+1) = newSR (i+1) / 10^10` and `fee i = [39151, 40917, 37500, ...] i` of `Uniform2753.Service.Tariff`.

Here the three per-tier quantities are functions `inv fee sr : Fin 3 -> Nat`:
* `inv i`: the `R` of the 2,752 `Low_i` bill (generator output),
* `fee i`: the 2,752 signing fee of tier `i` (Tariff row; 2,753 values `39151, 40917, 37500` do NOT carry over:
  they come from the 2,753 signature layout),
* `sr i`: `Uniform2752.Bridge.strict.SR (i+1)` (main: `11974504509, 11976707271, 11963683173`).
The two `decide +kernel` facts of the original (`inv i <= 2*S` and the `pwL` inequality) become hypotheses; they are
64-bit arithmetic, checked by the instantiating module, not here.  The rate is any `z` with `za <= z*S`
(`zS_rate.2` gives `za = 18446798701602677371` for `rate 3744996`).  NOT compiled (no toolchain). -/
namespace Uniform2752.Service.Fee.Ordinary
open Alias29.SearchCost
noncomputable section

theorem margin_of {z : ℝ} {R n sr za : ℕ} (hz : 0 ≤ z) (hl : (za : ℝ) ≤ z * S) (hn : n < 2 ^ 16)
    (ok : (R + 2 ^ 40) * 10 ^ 10 ≤ pwL za 16 n * sr) :
    (R : ℝ) / S + 1 / 2 ^ 24 ≤ (sr : ℝ) / 10 ^ 10 * z ^ n := by
  have h := root_pay (R := R) (m := 2 ^ 40) (sr := sr) (za := za) (n := n) hz hl hn ok
  rw [show (((2 ^ 40 : ℕ) : ℝ) / S) = 1 / 2 ^ 24 by norm_num [S]] at h
  exact h

theorem lowBase_of {R : ℕ} (h : R ≤ 2 * S) : (R : ℝ) / S ≤ 160 :=
  _root_.Uniform2752.Service.Fee.Ordinary.baseCap h

/-- The three tiers at once: the shape of `margin i` and `lowBase i` of the 2,753 module. -/
theorem margins_of {z : ℝ} {za : ℕ} (inv fee sr : Fin 3 → ℕ) (hz : 0 ≤ z) (hl : (za : ℝ) ≤ z * S)
    (hfee : ∀ i, fee i < 2 ^ 16)
    (ok : ∀ i, (inv i + 2 ^ 40) * 10 ^ 10 ≤ pwL za 16 (fee i) * sr i)
    (hinv : ∀ i, inv i ≤ 2 * S) (i : Fin 3) :
    (inv i : ℝ) / S ≤ 160 ∧
      (inv i : ℝ) / S + 1 / 2 ^ 24 ≤ (sr i : ℝ) / 10 ^ 10 * z ^ fee i :=
  ⟨lowBase_of (hinv i), margin_of hz hl (hfee i) (ok i)⟩

#print axioms margin_of
#print axioms margins_of
end
end Uniform2752.Service.Fee.Ordinary
