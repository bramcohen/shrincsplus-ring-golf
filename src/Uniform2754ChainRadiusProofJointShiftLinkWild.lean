import Uniform2754ChainRadiusProofJointShiftWild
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


def atDue (u q : ℕ) (A : PairCharges) (E : Evt) (G : MaxEvt) (p : ℕ) : Row → ℚ
  | .inl s => singleCost u q A E p s
  | .inr l => wildDue q A G p l

def instant (E : Evt) (G : MaxEvt) (b : Fin 11) : Row → ℚ
  | .inl s => E b s
  | .inr l => G b l

variable {q u : ℕ} {A : PairCharges} {D : EndCharges} {E : Evt} {G : MaxEvt}

theorem instantBound (hu : Width u) (h : Accounts u q A D) (gp : ∀ b l,0 ≤ G b l)
    (upper : ∀ b s,Sound s q → E b s ≤ G b s.base.lit)
    (K : PolicyRow) (p : ℕ) (r : Row) (ok : Forward.Safe q r) :
    atDue u q A E G (p+1) r ≤
      push u 26 q A K p (fun f => f r) (atDue u q A E G p) + instant E G (index p) r := by
  cases r with
  | inr l => rw [atDue,wildDue];rfl
  | inl s =>
    change Sound s q at ok
    rw [atDue,singleCost]
    refine add_le_add ?_ le_rfl
    change pairedStep s q 26 (current u (index p)) (A (index p) ∅ s.base.lit)
      (fun j n t c z => singleCost u q A E p (s.step j n t c z)) ≤
      pairedStep s q 26 (current u (index p)) (A (index p) ∅ s.base.lit)
      (fun j n t c z => atDue u q A E G p (chooseRow K p (s.step j n t c z)))
    unfold pairedStep
    apply planOrder (currentPos ..) ok
    intro n t c a
    split
    case isFalse => exact le_rfl
    apply sum_le_sum
    intro j hj
    have y := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hb : (index p).val < 8 := by unfold index; simp; omega
    have nz (z : Bool) := (le_max_left ..).trans (h.safe (index p) hb ∅ _ _ _ a.1 a.fit.2.1 j y z)
    have good (x : Marked) (hx : Sound x q) :
        singleCost u q A E p x ≤ atDue u q A E G p (chooseRow K p x) := by
      unfold chooseRow
      split
      · exact le_rfl
      exact wildBound hu h gp upper p x hx
    refine add_le_add (mul_le_mul_of_nonneg_left (good _ (ok.advance a y (by decide) (fun _ => rfl)))
      (nz false)) ?_
    by_cases e : j = s.base.lit+n
    · simp [e,h.stop]
    exact mul_le_mul_of_nonneg_left (good _ (ok.advance a y le_rfl (fun z => (e z).elim))) (nz true)

def LinearAt (q : ℕ) (T : SumAt Row) :=
  ∀ f g h : Row → ℚ, (∀ r,Forward.Safe q r → f r ≤ g r + h r) → T f ≤ T g + T h

def ledgerSum (E : Evt) (G : MaxEvt) (T : ℕ → SumAt Row) : ℕ → ℚ
  | 0 => T 0 (instant E G 7)
  | p+1 => ledgerSum E G T p + T (p+1) (instant E G (index p))

theorem tally (hu : Width u) (h : Accounts u q A D)
    (gp : ∀ b l,0 ≤ G b l) (ep : ∀ b s,0 ≤ E b s)
    (upper : ∀ b s,Sound s q → E b s ≤ G b s.base.lit)
    (T : ℕ → SumAt Row) (K : PolicyRow) (hT : ∀ p ≤ 7, LinearAt q (T p))
    (step : ∀ p < 7, Below q (push u 26 q A K p (T (p+1))) (T p))
    (p : ℕ) (hp : p ≤ 7) : T p (atDue u q A E G p) ≤ ledgerSum E G T p := by
  induction p with
  | zero =>
    have eq : atDue u q A E G 0 = instant E G 7 := by funext r;cases r <;> rfl
    rw [eq,ledgerSum]
  | succ p ih =>
    rw [ledgerSum]
    refine (hT _ hp _ _ _ (instantBound hu h gp upper K p)).trans (add_le_add ?_ le_rfl)
    refine (step _ hp (atDue u q A E G p) ?_).trans (ih (by omega))
    intro r ok
    cases r with
    | inl s => exact finePos h ep p s ok
    | inr l => exact wildPos gp p l
#print axioms tally
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
