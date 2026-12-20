import Windows93
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Rat.Star
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
namespace Short2755.Windows
set_option exponentiation.threshold 1000
-- Split the final reduction into the separate quantitative contracts from J9Bill.
-- These are rational majorants. Probabilistic proofs must still supply them.
def biasFactor : ℚ := 1+1/2^80
def combined (q : ℕ) (t e : ℚ) : ℚ :=
  biasFactor * (t + (tier*e + 1/2^160) + (q*halfRate + 1/2^366) + 33/10/2^130) + floorQ

theorem compose {w : Row} (hw : w ∈ table) {q : ℕ} (hq : w.lo ≤ q)
    {t e : ℚ} (ht : t ≤ tier*(q*tape w) + 2/2^160)
    (he : e ≤ q*early w) : combined q t e ≤ q * bill w := by
  have hpos : 0 < (w.lo : ℚ) := by exact_mod_cast (allChecked w hw).1
  have hq' : (w.lo : ℚ) ≤ q := by exact_mod_cast hq
  have hr : residual ≤ q * (residual / w.lo) := by
    calc
      _ = (w.lo : ℚ) * (residual / w.lo) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hq' (by unfold residual; positivity)
  have hf : floorQ ≤ q * (floorQ / w.lo) := by
    calc
      _ = (w.lo : ℚ) * (floorQ / w.lo) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hq' (by unfold floorQ; positivity)
  have hh : t + (tier*e + 1/2^160) + (q*halfRate + 1/2^366) + 33/10/2^130 ≤
      q * (tier * (tape w + early w) + halfRate + residual / w.lo) := by
    have ee := mul_le_mul_of_nonneg_left he (show 0 ≤ tier by unfold tier; positivity)
    unfold residual at hr ⊢
    linarith only [ht,ee,hr]
  have h := add_le_add (mul_le_mul_of_nonneg_left hh (show 0 ≤ biasFactor by unfold biasFactor; positivity)) hf
  unfold combined bill biasFactor at *
  linarith only [h]

theorem fromRates (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (rates : ∀ w ∈ table, w.lo ≤ q → q ≤ w.hi → ∃ t e : ℚ,
      p ≤ combined q t e ∧ t ≤ tier * (q * tape w) + 2/2^160 ∧ e ≤ q * early w) :
    p ≤ q / 2^127 := by
  apply conditional q low high
  intro w hw hl hh
  obtain ⟨_, _, hp, ht, he⟩ := rates w hw hl hh
  exact hp.trans (compose hw hl ht he)
#print axioms fromRates
end Short2755.Windows
