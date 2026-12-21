import Uniform2754ChainRadiusProofJointShiftLightSixEntryFix
/-!
UNTESTED (not built by the author).

The triangle certificate of SixEntryFix at every row cutoff slots (collectRowFrom): slots = 2 is the old guard.
No sorry.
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
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later


open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)

open WideFinal
namespace Six

namespace TaggedOK
open WideFinal.SmallLane

private theorem entryBlocksF (f : ℕ → ℕ) (n b : ℕ) :
    (∑ x ∈ range (b*n), f x) =
      ∑ l ∈ range b, ∑ e ∈ range n, f (e+n*l) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
    refine congrArg (fun z => (∑ l ∈ range b, ∑ e ∈ range n, f (e+n*l)) + z) ?_
    refine sum_congr rfl fun e _ => ?_
    rw [Nat.mul_comm b n,Nat.add_comm (n*b) e]

/-- UNTESTED.  The two row guards `k+e+l+slots <= q` and `k+x+e+l <= q` cut the square down to `e+l < span`. -/
def entrySpanFrom (slots q : ℕ) (w : Window) := q+1-(w.k+max slots w.x)

def entryTriangleFrom (slots : ℕ) (i : Fin 3) (q : ℕ) (Z : WideFinal.SmallLane.Panel)
    (off : Bool) (w : Window) :=
  sumTo (fun l => sumTo (fun e => collectRowFrom slots i q Z off w (e+(q+1)*l))
    (entrySpanFrom slots q w-l)) (entrySpanFrom slots q w)

theorem entryTriangleFrom_eq (slots : ℕ) (i : Fin 3) (q : ℕ) (Z : WideFinal.SmallLane.Panel)
    (off : Bool) (w : Window) :
    entryTriangleFrom slots i q Z off w = sumTo (collectRowFrom slots i q Z off w) ((q+1)^2) := by
  have small : entrySpanFrom slots q w ≤ q+1 := Nat.sub_le _ _
  have vanish (e l : ℕ) (he : e < q+1) (out : entrySpanFrom slots q w ≤ e+l) :
      collectRowFrom slots i q Z off w (e+(q+1)*l) = 0 := by
    unfold collectRowFrom
    dsimp only
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he,
      Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt he,zero_add]
    unfold entrySpanFrom at out
    rcases le_total slots w.x with h|h
    · rw [max_eq_right h] at out
      rw [if_neg (by omega)]
    rw [max_eq_left h] at out
    rw [if_neg (by omega)]
  unfold entryTriangleFrom
  simp only [sumTo_eq]
  rw [pow_two,entryBlocksF]
  refine Eq.trans ?_ (sum_subset (range_mono small) ?_)
  · refine sum_congr rfl fun l _ => ?_
    refine sum_subset (range_mono (le_trans (Nat.sub_le _ l) small)) ?_
    intro e he hout
    exact vanish e l (mem_range.mp he) (by simp only [mem_range] at hout; omega)
  · intro l _ hout
    refine sum_eq_zero fun e he => vanish e l (mem_range.mp he) ?_
    simp only [mem_range] at hout
    omega

/-- UNTESTED.  The triangle certificate gives `ReadyEndFrom` at every cutoff `slots`. -/
theorem readyEndFrom_of_triangle {slots : ℕ} {i : Fin 3} {q : ℕ} {Z : WideFinal.SmallLane.Panel}
    {V : CountFee}
    (pay : ∀ off w, tagged q w → entryTriangleFrom slots i q Z off w ≤ V off w.k) :
    ReadyEndFrom slots i q Z V := by
  intro off w hw
  rw [← entryTriangleFrom_eq]
  exact pay off w hw

#print axioms entryTriangleFrom_eq
#print axioms readyEndFrom_of_triangle
end TaggedOK
end Six
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
