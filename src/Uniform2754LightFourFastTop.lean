import Uniform2754LightFourFastDiv
/-!
UNTESTED (not built by the author).

Terminal source, rowwise.  `rowTerm` is the normalized row price of `fourFast_div`; `fourFast_le_rows` turns a rowwise
bound `rowTerm x <= g x` on the valid rows into a bound of `fourFast / rowUnit` by the sum of `g`; `terminal_of_rows`
turns `C / U <= G` and `3999 * ceil (2^144 * G) <= L` into `3999 * 2^144 * C <= L * U`, the shape of the terminal
source premise (`C = fourFast`, `U = rowUnit`, `G` the sum of band times menu price over the rows).  No `sorry`.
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

def rowTerm (R : ℕ) (i : Fin 3) (q : ℕ) (h : Bool) (w : Window) (x : ℕ) : ℚ :=
  (_root_.Alias29.Radix.unpack (Paired.Duty.RefinedGate.capBase w (Event.width i) 7 q)
      (Paired.Duty.RefinedGate.capCode w (Event.width i) 7 q) x : ℚ) /
      4096^((x%(q+1))+(x/(q+1))) *
    (((∑ d, WideFinal.contracted 5 R i q d h false w (x%(q+1)) (x/(q+1)) : ℕ) : ℚ) /
      ((8 * 23120^(w.k+(x%(q+1))+(x/(q+1))+1) * R : ℕ) : ℚ))

theorem fourFast_div_rows (R : ℕ) (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) :
    (fourFast R i q h j w : ℚ) / (rowUnit R q : ℚ) =
      ∑ x ∈ range ((q+1)^2), if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then rowTerm R i q h w x else 0 :=
  fourFast_div R i q h j w

theorem fourFast_le_rows (R : ℕ) (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) (g : ℕ → ℚ)
    (hg : ∀ x ∈ range ((q+1)^2), w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q → rowTerm R i q h w x ≤ g x) :
    (fourFast R i q h j w : ℚ) / (rowUnit R q : ℚ) ≤
      ∑ x ∈ range ((q+1)^2), if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then g x else 0 := by
  rw [fourFast_div_rows]
  refine sum_le_sum fun x hx => ?_
  by_cases hc : w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q
  · simp only [if_pos hc]
    exact hg x hx hc
  · simp only [if_neg hc]
    exact le_rfl

theorem terminal_of_rows (C U L : ℕ) (hU : 0 < U) (G : ℚ) (hC : (C : ℚ) / U ≤ G)
    (hL : 3999 * ⌈(2 : ℚ)^144 * G⌉₊ ≤ L) : 3999 * 2^144 * C ≤ L * U := by
  have hU' : (0 : ℚ) < U := by exact_mod_cast hU
  have h1 : (C : ℚ) ≤ G * U := (div_le_iff₀ hU').mp hC
  have h2 : (2 : ℚ)^144 * G ≤ ⌈(2 : ℚ)^144 * G⌉₊ := Nat.le_ceil _
  have hL' : (3999 : ℚ) * ⌈(2 : ℚ)^144 * G⌉₊ ≤ L := by exact_mod_cast hL
  have h3 : (3999 : ℚ) * 2^144 * C ≤ L * U := by
    calc (3999 : ℚ) * 2^144 * C ≤ 3999 * 2^144 * (G * U) := by gcongr
      _ = 3999 * U * (2^144 * G) := by ring
      _ ≤ 3999 * U * ⌈(2 : ℚ)^144 * G⌉₊ := by gcongr
      _ = U * (3999 * ⌈(2 : ℚ)^144 * G⌉₊) := by ring
      _ ≤ U * L := by gcongr
      _ = L * U := by ring
  exact_mod_cast h3

#print axioms fourFast_le_rows
#print axioms terminal_of_rows
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
