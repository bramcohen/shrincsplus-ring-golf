import Uniform2754ChainWarmProofForward
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

def Safe (q : ℕ) : Row → Prop
  | .inl s => Sound s q
  | .inr _ => True

def Below (q : ℕ) (f g : SumAt Row) :=
  ∀ c : Row → ℚ, (∀ r, Safe q r → 0 ≤ c r) → f c ≤ g c

variable {u k q : ℕ} {A : PairCharges} {D : EndCharges} (d : Fin 4) (W : Library) (K : PolicyRow)

theorem fineCost (h : Accounts u q A D) (p : ℕ) {s : Marked} (hs : Sound s q) :
    0 ≤ fine u k q d A D W K p s := by
  induction p generalizing s with
  | zero =>
    rw [fine]
    simpa only [sum_empty] using
      (Adjusted.pooledBound (k:=k) h hs ∅ 0 d (PhysicalSum.ChainRim.Temperature.joint W q d))
  | succ p ih =>
    rw [fine]
    have hb : (index p).val < 8 := by unfold index; simp; omega
    have e : (0 : ℚ) = ∑ i ∈ (∅ : Finset ℕ),taggedEstimate u k q (index p) ∅ s
        (fun _ _ _ _ _ => (0:ℚ)) := by rw [sum_empty]
    refine e.le.trans (ChainRim.pairMany (∅ : Finset ℕ) (fun _ _ _ _ _ _ => 0) _ _
      hs ?_ (h.stop _ _ _) ?_)
    · exact fun n t c r _ j hj z => h.safe (index p) hb ∅ _ _ _ r.1 r.fit.2.1 j hj z
    intro n t c r _ j hj z hz
    refine ⟨by simp,fun guard => ?_⟩
    rw [sum_empty]
    try dsimp only
    split
    · exact ih (hs.advance r hj hz guard)
    exact nonnegative ..

theorem safeCost (h : Accounts u q A D) (p : ℕ) (r : Row) (ok : Safe q r) :
    0 ≤ eval u k q d A D W K p r := by
  cases r with
  | inl s => exact fineCost d W K h p ok
  | inr l => exact nonnegative ..

/-- The seven supplied tables may round upward independently. They only
    need to dominate each exact step on valid inputs of the next stage. -/
theorem traceBound (h : Accounts u q A D) (T : ℕ → SumAt Row)
    (start : Below q (seed u q K) (T 7))
    (steps : ∀ p < 7, Below q (push u k q A K p (T (p+1))) (T p)) :
    traverse u k q A K 7 (seed u q K) (eval u k q d A D W K 0) ≤
      T 0 (eval u k q d A D W K 0) := by
  have down (p : ℕ) (hp : p ≤ 7) :
      T p (eval u k q d A D W K p) ≤ T 0 (eval u k q d A D W K 0) := by
    induction p with
    | zero => exact le_rfl
    | succ p ih =>
      rw [pushExact u k q d A D W K p (T (p+1))]
      exact (steps p hp _ (safeCost d W K h p)).trans (ih (by omega))
  rw [←traverseExact]
  exact (start _ (safeCost d W K h 7)).trans (down 7 le_rfl)

#print axioms traceBound
