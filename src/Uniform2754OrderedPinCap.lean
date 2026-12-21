import Uniform2754OrderedPinRows
import Uniform2754OrderedDateTwelveAt

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews.Pins
open Contacts Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

open Partial _root_.Uniform2754.OrderedAssign

def inflation : ℚ := 2^36 / (2048 * laps)

private theorem scale (n : ℕ) (a b c d t : ℚ) (h : a*b/c = d) :
    a^n * (b^n*t/c^n) = d^n*t := by
  rw [←h,div_pow,mul_pow]
  ring

private theorem sample_card :
    Fintype.card Sample = 2049 * 256 * (15 * laps) := by
  simp only [Sample,Copy,Fintype.card_prod,bitCount,Fintype.card_fin,show (2:ℕ)^8=256 by decide]

private theorem factor :
    (2049 / 2048 : ℚ) * (15 * 2^44) / (Fintype.card Sample : ℚ) = inflation := by
  rw [sample_card]
  decide +kernel

private theorem normalize (n : ℕ) (t : ℚ) :
    (2049/2048:ℚ)^n * (((15*2^44)^n * t) / (Fintype.card (Fin n → Sample) : ℚ)) =
    inflation^n * t := by
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact scale n _ _ _ _ t factor

theorem sample_avg (n : ℕ) (w : Path) (hw : (w.site 0).val < 16) :
    (2049/2048:ℚ)^n * avg (fun x : Fin n → Sample =>
      avg (finalMean w (path ⟨(w.site 0).val,hw⟩ ∘ x))) ≤
      inflation^n * dateTwelveSum table8 n := by
  rw [avg]
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ((sample_sum w hw).trans (bound_le n))
      (Nat.cast_nonneg _)) (by positivity)).trans_eq (normalize n _)

def Scalar : Prop := DateTwelveBoundAt (286/10^10) table8

theorem scalar_le (h : Scalar) : inflation^77 * dateTwelveSum table8 77 ≤ 1 / 2^25 := by
  unfold Scalar DateTwelveBoundAt at h
  refine (mul_le_mul_of_nonneg_left h (by unfold inflation laps; positivity)).trans ?_
  unfold inflation laps
  decide +kernel

#print axioms sample_avg
#print axioms scalar_le
