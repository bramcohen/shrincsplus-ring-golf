import Uniform2754LightFourFastTop
/-!
UNTESTED (not built by the author).

First-payment source, rowwise.  The same row normalization as `fourFast_div`, for the four-menu sum of `fast` at
arbitrary `(h, j)` (the first payment is `h = false`, `j = true`): `fastSum_div` is the row-sum identity divided by the
row unit, `fastSum_le_rows` the termwise bound, and `first_of_rows` turns `C / U <= G` and `ceil (2^144 * G) <= L` into
`2^144 * C <= L * U`, the shape of the first-payment source premise.  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint

set_option exponentiation.threshold 1500000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000

open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)

namespace Reuse
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank

namespace Later

def rowTermAt (R : ℕ) (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) (x : ℕ) : ℚ :=
  (_root_.Alias29.Radix.unpack (Paired.Duty.RefinedGate.capBase w (Event.width i) 7 q)
      (Paired.Duty.RefinedGate.capCode w (Event.width i) 7 q) x : ℚ) /
      4096^((x%(q+1))+(x/(q+1))) *
    (((∑ d, WideFinal.contracted 5 R i q d h j w (x%(q+1)) (x/(q+1)) : ℕ) : ℚ) /
      ((8 * 23120^(w.k+(x%(q+1))+(x/(q+1))+1) * R : ℕ) : ℚ))

theorem fastSum_div (R : ℕ) (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) :
    ((∑ d, fast 5 R i q d h j w : ℕ) : ℚ) / (rowUnit R q : ℚ) =
      ∑ x ∈ range ((q+1)^2), if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then rowTermAt R i q h j w x else 0 := by
  have e : (∑ d, fast 5 R i q d h j w) =
      ∑ x ∈ range ((q+1)^2), rowWeight q (Event.width i) w x *
        ∑ d, WideFinal.contracted 5 R i q d h j w (x%(q+1)) (x/(q+1)) := by
    unfold fast
    rw [sum_comm]
    exact sum_congr rfl fun x _ => (mul_sum _ _ _).symm
  rw [e, Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  by_cases hc : w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q
  · rw [if_pos hc]
    unfold rowTermAt
    rw [rowScale R q w.k (x%(q+1)) (x/(q+1)) _ _ (by omega)]
    unfold rowWeight
    simp only [if_pos hc]
    try rfl
  · rw [if_neg hc]
    unfold rowWeight
    simp [hc]

theorem fastSum_le_rows (R : ℕ) (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) (g : ℕ → ℚ)
    (hg : ∀ x ∈ range ((q+1)^2), w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q → rowTermAt R i q h j w x ≤ g x) :
    ((∑ d, fast 5 R i q d h j w : ℕ) : ℚ) / (rowUnit R q : ℚ) ≤
      ∑ x ∈ range ((q+1)^2), if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then g x else 0 := by
  rw [fastSum_div]
  refine sum_le_sum fun x hx => ?_
  by_cases hc : w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q
  · simp only [if_pos hc]
    exact hg x hx hc
  · simp only [if_neg hc]
    exact le_rfl

theorem first_of_rows (C U L : ℕ) (hU : 0 < U) (G : ℚ) (hC : (C : ℚ) / U ≤ G)
    (hL : ⌈(2 : ℚ)^144 * G⌉₊ ≤ L) : 2^144 * C ≤ L * U := by
  have hU' : (0 : ℚ) < U := by exact_mod_cast hU
  have h1 : (C : ℚ) ≤ G * U := (div_le_iff₀ hU').mp hC
  have h2 : (2 : ℚ)^144 * G ≤ ⌈(2 : ℚ)^144 * G⌉₊ := Nat.le_ceil _
  have hL' : (⌈(2 : ℚ)^144 * G⌉₊ : ℚ) ≤ L := by exact_mod_cast hL
  have h3 : (2 : ℚ)^144 * C ≤ L * U := by
    calc (2 : ℚ)^144 * C ≤ 2^144 * (G * U) := by gcongr
      _ = U * (2^144 * G) := by ring
      _ ≤ U * ⌈(2 : ℚ)^144 * G⌉₊ := by gcongr
      _ ≤ U * L := by gcongr
      _ = L * U := by ring
  exact_mod_cast h3

#print axioms fastSum_le_rows
#print axioms first_of_rows
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
