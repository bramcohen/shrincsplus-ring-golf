import Uniform2754OrderedGapSlope
import Uniform2754OrderedGapLanes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
noncomputable section
set_option maxHeartbeats 2600000

theorem DecreasingRatio.maximum {v : ℕ → ℚ} (h : DecreasingRatio v) (nn : ∀ i,0 ≤ v i)
    {m : ℕ} (pos : 0 < v m) (left : v (m-1) ≤ v m) (right : v (m+1) ≤ v m)
    (d : ℕ) : v d ≤ v m := by
  have up (i : ℕ) (hi : i < m) : v i ≤ v (i+1) := by
    have e := h i (m-1) (by omega)
    rw [show m-1+1=m by omega] at e
    exact le_of_mul_le_mul_right (e.trans (mul_le_mul_of_nonneg_left left (nn _))) pos
  have down (i : ℕ) (hi : m ≤ i) : v (i+1) ≤ v i := by
    have e := h m i hi
    exact le_of_mul_le_mul_left (e.trans (mul_le_mul_of_nonneg_right right (nn _))) pos
  rcases le_total m d with a|a
  · induction d, a using Nat.le_induction with
    | base => exact le_rfl
    | succ d hd ih => exact (down d hd).trans ih
  induction a using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ d hd ih => exact (up d (by omega)).trans ih

namespace Physical
variable {n j m : ℕ} {k : Fin 3} {o : ℚ} {s : Tier}

theorem tilted_ratio (ho : 0 < o) :
    DecreasingRatio (fun d => forecast n k j s d / o^d) := by
  have e : 1 ≤ degreeScale k.val (j+1) := le_max_left ..
  have f := DecreasingRatio.coeff n (Envelope.rates s.high s.mid s.recent)
    (fun _ => by unfold Envelope.rates; split_ifs <;> norm_num)
  have t := f.geometric (x:=2)
    (show 0 ≤ degreeScale k.val (j+1)/2048/o by positivity)
  simpa only [forecast,div_pow,mul_div_assoc] using t

theorem peak_at (ho : 0 < o) (hm : m ≤ n)
    (pos : 0 < forecast n k j s m)
    (left : forecast n k j s (m-1) / o^(m-1) ≤ forecast n k j s m / o^m)
    (right : forecast n k j s (m+1) / o^(m+1) ≤ forecast n k j s m / o^m) :
    peak n k j o s = forecast n k j s m / o^m := by
  apply le_antisymm
  · refine sup'_le _ _ fun d _ => ?_
    exact (tilted_ratio (n:=n) (k:=k) (j:=j) (s:=s) ho).maximum
      (fun a => div_nonneg (forecastNN s a) (by positivity))
      (m:=m) (div_pos pos (by positivity)) left right d
  exact (div_le_iff₀ (pow_pos ho m)).mpr (peak_valid ho s m hm)

#print axioms peak_at
end Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
