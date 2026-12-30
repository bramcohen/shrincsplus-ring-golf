import HeavyControlsLast2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
variable {n : ℕ} {k : Fin 3} {x : Ticket} {p : Fin 44} {v : Population k n p.val x}
    {b y : Bucket n}

theorem univ_inventory (s d : ℕ) (v : Population k n p.val x) :
    inventory univ univ (Census.actualEntry s d v) = Census.picked s d v := by
  simp only [inventory,mem_univ,if_true,Census.picked]
  <;> rfl

def laneBill40 (p : Fin 44) (d : ℕ) (v : Population k n p.val x) :=
  ∑ g ∈ templates (span p.val) d,
    applyLanes (lanes40 v) (Fourth.ending p g) (univ : Finset (Fin n)).toList 0 0

def laneBill44 (p : Fin 44) (d : ℕ) (v : Population k n p.val x) :=
  ∑ g ∈ templates (span p.val) d,
    sizeFactor g.length *
      applyLanes (lanes44 v) (Close.ending p g) (univ : Finset (Fin n)).toList 0 0

theorem basket_price40 (gen : generated v b) (hit : Reentry.Uniform2754.HighSource.history v.H y)
    (a : Snapshot v) (lo : 36 ≤ p.val) (hi : p.val < 40) (m : Fin 9) :
    Fourth.basket40 p m (Fourth.cohort40 p m v) ≤
      (leave v a.keep).cost * a.profile.coeff n (m.val+3) * laneBill40 p (m.val+3) v := by
  unfold Fourth.basket40 laneBill40
  rw [mul_sum]
  refine sum_le_sum fun g _ => ?_
  have h := inventory_price a lo p.isLt 40 (m.val+3) (m.val+3) 0 0 _
    (controls40 gen hit lo hi _) _ (Fourth.endNN p g)
  rw [univ_inventory] at h
  exact h

theorem basket_price44 (gen : generated v b) (hit : Reentry.Uniform2754.HighSource.history v.H y)
    (a : Snapshot v) (lo : 40 ≤ p.val) (d : ℕ) :
    Close.basket44 p d (Close.cohort44 p d v) ≤
      (leave v a.keep).cost * a.profile.coeff n d * laneBill44 p d v := by
  unfold Close.basket44 laneBill44
  rw [mul_sum]
  refine sum_le_sum fun g _ => ?_
  have h := inventory_price a (by omega) p.isLt 44 d d 0 0 _
    (controls44 gen hit lo p.isLt _) _ (Close.endNN p g)
  rw [univ_inventory] at h
  rw [mul_comm _ (sizeFactor g.length),mul_assoc,mul_left_comm _ (sizeFactor g.length)]
  exact mul_le_mul_of_nonneg_left h (by unfold sizeFactor; split <;> norm_num)

#print axioms univ_inventory
#print axioms basket_price40
#print axioms basket_price44
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
