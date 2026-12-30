import Uniform2754ChainRimStack
/-! SourceLean2752.md. Linear transport through the degree-dependent recurrence. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option autoImplicit false
namespace MenuDP

def PreservesAdd (V : NOp) := ∀ x y, V (x+y) = V x + V y

namespace PreservesAdd

theorem advance (v : ℕ → Ticket) : PreservesAdd (push v) := by
  intro x y
  funext n s j
  cases n with
  | zero => simp [push]
  | succ n =>
    by_cases hs : s = 0 <;> by_cases hj : j = 0 <;>
      simp [push,hs,hj] <;> ring

theorem charge (b : ℕ) : PreservesAdd (chargeN b) := by
  intro x y
  funext n s j
  exact Nat.mul_add _ _ _

theorem iterate {V : NOp} (h : PreservesAdd V) (m : ℕ) :
    PreservesAdd (fun x => many V x m) := by
  intro x y
  induction m with
  | zero => rfl
  | succ n ih =>
    change many V (x+y) n = many V x n + many V y n at ih
    simp only [many,ih,h _ _]

theorem cooked (R : Recipe) (V : ℕ → NOp) (hv : ∀ i, PreservesAdd (V i))
    (fuel h k : ℕ) : PreservesAdd (fun x => cook R V x fuel h k) := by
  intro x y
  change cook R V (x+y) fuel h k = cook R V x fuel h k + cook R V y fuel h k
  induction fuel generalizing h k with
  | zero => rfl
  | succ n ih =>
    simp only [cook]
    by_cases z : k = 0
    · simp only [if_pos z]
    simp only [if_neg z]
    cases R.quote h k with
    | stop => rfl
    | draw =>
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih,hv i _ _,charge _ _ _]
    | split c =>
      by_cases stop : k ≤ c*h
      · simp only [if_pos stop]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro m _
        have hm : ∀ a b, many (V h) (a+b) m = many (V h) a m + many (V h) b m :=
          iterate (hv h) m
        by_cases done : k ≤ m*h
        · simp only [if_pos done,hm,charge _ _ _]
        · simp only [if_neg done,ih,hm,charge _ _ _]
      · simp only [if_neg stop]

theorem scalar {V : NOp} (h : PreservesAdd V) (b : ℕ) (x : Tickets) :
    V (chargeN b x) = chargeN b (V x) := by
  induction b with
  | zero =>
    have e : V 0 = V 0 + V 0 := by simpa only [zero_add] using h 0 0
    have z : V 0 = 0 := by
      funext n s j
      have eq := congrFun (congrFun (congrFun e n) s) j
      simp only [Pi.add_apply] at eq
      change V 0 n s j = 0
      omega
    have cz (y : Tickets) : chargeN 0 y = 0 := by
      funext n s j
      exact Nat.zero_mul _
    rw [cz,cz,z]
  | succ b ih =>
    have step (y : Tickets) : chargeN (b+1) y = chargeN b y + y := by
      funext n s j
      exact Nat.succ_mul _ _
    rw [step,step,h _ _,ih]

theorem early (q : ℕ) (big : Bool) (C : Finset Wide.Ticket) :
    PreservesAdd (earlyI q big C) := by
  unfold earlyI
  split
  · exact advance _
  · exact fun _ _ => (zero_add _).symm

theorem late (q : ℕ) (big : Bool) (C : Finset Wide.Ticket) :
    PreservesAdd (lateI q big C) := by
  unfold lateI
  split
  · exact advance _
  · exact fun _ _ => (zero_add _).symm

#print axioms advance
#print axioms charge
#print axioms iterate
#print axioms cooked
#print axioms scalar
#print axioms early
#print axioms late
end PreservesAdd
end MenuDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
