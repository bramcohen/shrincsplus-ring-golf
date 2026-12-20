import Uniform2754IncompleteWaveSlipPoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
open _root_.Uniform2754.IncompleteRows (blocks)
theorem onProd {X S : Finset (Fin n)} (sub : X ⊆ S) (f : Fin n → ℚ) :
    (∏ j ∈ S, if j ∈ X then f j else 1) = ∏ j ∈ X, f j := by
  rw [←prod_sdiff sub,prod_eq_one (fun j hj => if_neg (mem_sdiff.mp hj).2),one_mul]
  exact prod_congr rfl fun j hj => if_pos hj

namespace Leg
variable (l : Leg n)

def point (B : ℕ) (j : Fin n) : ℚ :=
  (if j ∈ l.u.owners then bitCost (l.u.x j).1 else 1) *
  (if j ∈ l.z.names then (l.z.point j (j ∈ l.c.reused) : ℚ) else 1) *
  (if j ∈ l.c.ordinary then ((blocks B).ret : ℚ) else 1)

theorem pointNN (B : ℕ) (j : Fin n) : 0 ≤ l.point B j := by
  unfold point bitCost
  split_ifs <;> positivity

theorem pointProd {B : ℕ} {k : Fin 3} {r : Ticket} {b : Bucket n} {S : Finset (Fin n)}
    (phy : l.Physical k r b B) (sub : l.early ∪ l.late ⊆ S) :
    (∏ j ∈ S, l.point B j) = l.bitFee B := by
  rw [l.total,l.owners,l.repairs] at sub
  have o : l.u.owners ⊆ S := Subset.trans subset_union_left (Subset.trans subset_union_left sub)
  have z : l.z.names ⊆ S := Subset.trans subset_union_right (Subset.trans subset_union_left sub)
  have d : l.c.ordinary ⊆ S := l.ordinarySub.trans (sdiff_subset.trans o)
  have fee := Slip.pointProd l.repairSub (l.u.free phy.valid.choice).2 phy.matched.1
  simp only [point,prod_mul_distrib,onProd o,onProd z,onProd d,prod_const,bitFee,←fee]
  push_cast
  rw [←l.u.split.1,prod_union l.u.split.2,wordBits]
  simp [entryCost,arrivalPrice,filterPrice,every]

#print axioms pointProd
end Leg
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
