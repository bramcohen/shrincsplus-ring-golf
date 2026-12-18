import Uniform2754ChainOrderedProofNear
import Uniform2754ChainOrderedProofLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover

def amount (j : Fin 44) (k : Fin 3) (n : ℕ) (m : Fin 9) (g : List Tile) :=
  let F := drawPrice k n j.val g
  if stopHere j m then stopped j.val (generation g) F else avg F

theorem amountEq {j : Fin 44} {k : Fin 3} {n : ℕ} {m : Fin 9} {g : List Tile}
    (a : g ∈ filtered k n j.val m) :
    amount j k n m g = avg (drawPrice k n j.val g) := by
  unfold amount
  split
  next h =>
    unfold stopHere at h
    have l := (nearSlot a (by omega)).2.1
    exact stopped_eq _ _ _ (by omega)
  rfl

def account (j : Fin 44) (k : Fin 3) (i : Fin 28) :=
  ∑ m : Fin 9, if ordered j m then ∑ g ∈ filtered k (i.val+1) j.val m,
    amount j k (i.val+1) m g else 0

theorem directPhysical (j : Fin 44) (k : Fin 3) (i : Fin 28) :
    direct j k i ≤ scale k i * (Load.unitCap k * account j k i) := by
  unfold direct account
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro m _
  by_cases h : ordered j m
  · have short : m.val < 8 ∨ 35 ≤ j.val := by unfold ordered at h; split_ifs at h <;> omega
    rw [if_pos h,if_pos h,part]
    apply mul_le_mul_of_nonneg_left _ (by unfold scale Load.commonPrice Load.common; positivity)
    apply le_trans (filteredPrice j.isLt m short)
    apply le_of_eq
    apply congrArg (Load.unitCap k * ·)
    unfold avg
    rw [sum_comm,sum_div]
    apply sum_congr rfl
    intro g hg
    exact (amountEq hg).symm
  simp [h]
#print axioms directPhysical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
