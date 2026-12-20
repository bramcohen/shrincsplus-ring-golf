import Uniform2754IncompleteWaveRaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteRows (Roots)
variable {R : Roots} {a b i r : ℕ}

def discount (R : Roots) (r a b : ℕ) : ℚ :=
  R.up r ((1 / 2^(b-a))^(r-1))

theorem lagLe (mono : Monotone (R.up r)) (h : b ≤ i) :
    lagPrice R r a i ≤ discount R r a b := by
  unfold lagPrice discount
  apply NNRat.cast_le.mpr
  apply mono
  have u : (1:ℚ≥0) / 2^min 2 (a-i) ≤ 1 :=
    div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  refine (mul_le_of_le_one_left (by positivity) u).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem feeLe {B : ℕ} (v : Role) (ht : t+11 ≤ B) (h : b ≤ v.lag) :
    fee (t+11) (B+v.lag) v.bits ≤
      2^(t+22-B-b) / 2048 / 2^v.bits.length := by
  unfold fee base
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem discountZero (c : Checks R) (lo : 2 ≤ r) (hi : r ≤ 28) :
    discount R r a 0 = 1 := by
  simp [discount,c.unit r lo hi]

theorem discountFour (R : Roots) (r a j : ℕ) :
    discount R r a 4 ^ j = (factor R r (4-a) j 0 : ℚ) := by
  simp [discount,factor]

#print axioms lagLe
#print axioms feeLe
#print axioms discountFour
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
