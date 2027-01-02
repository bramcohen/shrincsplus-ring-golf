import HeavyFunding2752
import HeavyRankCap2752
import Uniform2754LatePrefixSlots
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def pt (r : Row) (t d : ℕ) : ℚ := (point r.width t d false : ℚ) / 2^48

def directRate (r : Row) (t : ℕ) := pt r t 2049 + 3 * pt r t 1024 / 2
def pairRate (r : Row) (t : ℕ) := 5 * pt r (t+1) 1024 * pt r (t+1) 1023
def perSlot (r : Row) (t : ℕ) := directRate r t + ((r.lanes-1 : ℕ) : ℚ) * pairRate r t
def growth (r : Row) (t : ℕ) : ℚ :=
  if t = r.last then 1 else 1 + r.lanes * perSlot r t

theorem perSlot_nn (r : Row) (t : ℕ) : 0 ≤ perSlot r t := by
  unfold perSlot directRate pairRate pt
  positivity

theorem growth_nn (r : Row) (t : ℕ) : 0 ≤ growth r t := by
  unfold growth
  have := perSlot_nn r t
  split <;> positivity

theorem point_max (u t d : ℕ) (b : Bool) :
    point u t d b ≤ point u t d false := by
  cases b
  · exact le_rfl
  · exact point_mono _ _ _ _

theorem total_cap (r : Row) (s : State) (t : ℕ) (a : Bool) (date d m : ℕ) :
    s.total r t a date d m ≤ m * point r.width date d false := by
  unfold State.total
  dsimp only
  split
  · exact Nat.mul_le_mul_left _ (point_max _ _ _ _)
  · next no =>
      let z := if s.group = 7 then r.lanes else 2*s.group
      have le : z ≤ m := by
        by_contra! big
        apply no
        have small : m ≤ (if s.group = 7 then r.lanes else 2*s.group) := big.le
        simp [small]
      refine (Nat.add_le_add (Nat.mul_le_mul_left z (point_max _ _ _ _))
        (Nat.mul_le_mul_left (m-z) (point_mono _ _ _ false))).trans_eq ?_
      rw [← Nat.add_mul,Nat.add_sub_of_le le]

theorem total_rate (r : Row) (s : State) (t : ℕ) (a : Bool) (date d m : ℕ) :
    (s.total r t a date d m : ℚ) / 2^48 ≤ m * pt r date d := by
  rw [pt,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast total_cap r s t a date d m) (by positivity)

theorem slot_sum {r : Row} {s : State} (h : Counts r s) :
    s.slots r false + s.slots r true ≤ r.lanes := by
  have hn := h.count
  simp [State.slots] <;> omega

theorem slot_rest {r : Row} {s : State} (h : Counts r s) (a : Bool)
    (ha : s.slots r a ≠ 0) :
    (s.slots r false - (a == false).toNat) + (s.slots r true - (a == true).toNat)
      ≤ r.lanes - 1 := by
  have hn := slot_sum h
  cases a <;> simp <;> omega

#print axioms perSlot_nn
#print axioms growth_nn
#print axioms point_max
#print axioms total_cap
#print axioms total_rate
#print axioms slot_sum
#print axioms slot_rest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
