import Uniform2754ChainRadiusProofJointShiftLightWalk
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
/-- A canonical window: it fits (`valid`), its three tags are below four, and a tag is zero when its age count is zero.
These are the windows the transition `fullStep` produces from a canonical window. -/
def canon (w : Window) (q : ℕ) : Prop :=
  valid w q ∧ w.tx < 4 ∧ w.ty < 4 ∧ w.tz < 4 ∧ (w.x = 0 → w.tx = 0) ∧ (w.y = 0 → w.ty = 0) ∧
    (w.z = 0 → w.tz = 0)

/-- UNTESTED.  Monotonicity of the transition cost in the continuation, on canonical windows only: from a
canonical window every stepped window of the sum is canonical. -/
theorem nextLe (C u b q : ℕ) (w : Window) (hw : canon w q) (i j : Bool) (M : ℕ → ℕ)
    (F G : Paired.Duty.Numeric.Kernel) (n : ℕ)
    (hg : ∀ a x, canon x q → F a true x ≤ G a true x) :
    vectorCost C u b q w i j M F n ≤ vectorCost C u b q w i j M G n := by
  unfold vectorCost
  split
  · next h =>
    refine Nat.mul_le_mul_left _ (sum_le_sum fun s hs => sum_le_sum fun a _ =>
      sum_le_sum fun t _ => Nat.mul_le_mul_left _ ?_)
    have hh := mem_range.mp hs
    have ht := t.isLt
    refine hg _ _ ?_
    simp only [canon, valid] at hw ⊢
    obtain ⟨hv, h1, h2, h3, h4, h5, h6⟩ := hw
    simp only [Paired.Duty.fullStep]
    split_ifs <;> omega
  · exact le_rfl

/-- UNTESTED.  The walk is below a table of per-stage fee ceilings `Φ m` on valid windows as soon as the
base continuation is below `Φ 0` and each stage ceiling covers one transition step computed with the
previous ceiling.  The stage checks `hs` are the per-window fee checks. -/
theorem walk_le_of_fees (C u q : ℕ) (F : Paired.Duty.Numeric.Kernel) (Φ : ℕ → Paired.Duty.Numeric.Kernel)
    (h0 : ∀ a x, canon x q → F a true x ≤ Φ 0 a true x)
    (hs : ∀ m, m < 7 → ∀ i w, canon w q →
      ∑ n ∈ range (q+1), vectorCost C u (7-(m+1)) q w i true
        (incomingWord u (7-(m+1)) q w) (Φ m) n ≤ Φ (m+1) i true w) :
    ∀ m, m ≤ 7 → ∀ a x, canon x q → walk C u q F m a true x ≤ Φ m a true x := by
  intro m
  induction m with
  | zero => intro _ a x hx; exact h0 a x hx
  | succ m ih =>
    intro hm a x hx
    have hm7 : m < 7 := by omega
    have ihm := ih (by omega)
    simp only [walk]
    exact (sum_le_sum fun n _ => nextLe C u _ q x hx a true _ _ _ n ihm).trans (hs m hm7 a x hx)

/-- UNTESTED.  The seventh stage of the walk, at any window and any first two bits (the root of a load uses
`false false`), is below a bound `B` as soon as one more step computed with the sixth ceiling is. -/
theorem walk_seven_le (C u q : ℕ) (F : Paired.Duty.Numeric.Kernel) (Φ : ℕ → Paired.Duty.Numeric.Kernel)
    (h0 : ∀ a x, canon x q → F a true x ≤ Φ 0 a true x)
    (hs : ∀ m, m < 7 → ∀ i w, canon w q →
      ∑ n ∈ range (q+1), vectorCost C u (7-(m+1)) q w i true
        (incomingWord u (7-(m+1)) q w) (Φ m) n ≤ Φ (m+1) i true w)
    (i j : Bool) (w : Window) (hw : canon w q) (B : ℕ)
    (hroot : ∑ n ∈ range (q+1), vectorCost C u 0 q w i j (incomingWord u 0 q w) (Φ 6) n ≤ B) :
    walk C u q F 7 i j w ≤ B := by
  have h6 := walk_le_of_fees C u q F Φ h0 hs 6 (by omega)
  calc walk C u q F 7 i j w
      = ∑ n ∈ range (q+1), vectorCost C u (7-(6+1)) q w i j (incomingWord u (7-(6+1)) q w)
          (walk C u q F 6) n := rfl
    _ ≤ ∑ n ∈ range (q+1), vectorCost C u (7-(6+1)) q w i j (incomingWord u (7-(6+1)) q w) (Φ 6) n :=
        sum_le_sum fun n _ => nextLe C u _ q w hw i j _ _ _ n h6
    _ ≤ B := hroot

#print axioms nextLe
#print axioms walk_le_of_fees
#print axioms walk_seven_le
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
