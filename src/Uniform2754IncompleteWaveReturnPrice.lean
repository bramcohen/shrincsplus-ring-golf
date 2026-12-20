import Uniform2754IncompleteWaveOrdinaryBack
import Uniform2754IncompleteWaveChainBack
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
namespace Leg
variable {l : Leg n} {j : Fin n} {B : ℕ} {k : Fin 3}

theorem returnRate (branch : B = 28 ∨ B = 32) : (1/512 : ℚ) ≤ (blocks B).ret := by
  rcases branch with rfl|rfl
  · change (1/512 : ℚ) ≤ ((2⁻¹ ^ 9 : ℚ≥0) : ℚ)
    norm_num
  change (1/512 : ℚ) ≤ ((2⁻¹ ^ 8 : ℚ≥0) : ℚ)
  norm_num

theorem ordinaryPrice (branch : B = 28 ∨ B = 32) (used : j ∈ l.u.owners)
    (late : j ∈ l.c.Z) (bs : List Bool) (v : Role) :
    Anchored k B (l.delay j) (l.returns k B bs j v) (l.point B j * roleMass v) := by
  have gone : survives (l.u.x j).1 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    apply disjoint_left.mp l.c.unpaid _ late
    rw [l.live,Stage.survivors,Terminal.liveSet,mem_filter]
    exact ⟨used,h⟩
  have hit : j ∈ l.c.ordinary := mem_inter.mpr ⟨late,by rw [l.owners]; exact used⟩
  have z := disjoint_left.mp l.separate used
  have cost : l.point B j = bitCost (l.u.x j).1 * ((blocks B).ret : ℚ) := by
    simp [point,used,z,hit]
  refine ⟨RunReturn k B bs (l.u.x j).1 v,?_,?_⟩
  · intro D h
    rw [cost]
    refine le_trans (ordinaryBack (by omega : B+4 ≤ 44) (mem_filter.mp used).2 gone D h) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (returnRate branch)
      (by unfold bitCost; positivity)) (by unfold roleMass; positivity)
  rintro r _ ⟨⟨b,phy,eq,rfl⟩,land⟩
  have d : l.delay j = 0 :=
    if_neg (disjoint_left.mp (l.disjoint phy.valid) (earlyOwner used))
  refine ⟨snapshotRole k B 0 r (b j),⟨r,b j,eq,phy.seen.model j (mem_univ _),land,rfl⟩,
    d.le,rfl,?_,?_⟩
  · simp only [snapshotRole]; omega
  rw [d]
  simp

def RepairBack (k : Fin 3) (n B : ℕ) :=
  ∀ (l : Leg n) (j : Fin n), j ∈ l.z.names → j ∈ l.c.Z →
    ∀ (bs : List Bool) (v : Role), Anchored k B (l.delay j) (l.returns k B bs j v)
      (l.point B j * roleMass v)

theorem oneOfRepair (branch : B = 28 ∨ B = 32) (repair : RepairBack k n B) :
    OneBack k n B := by
  intro l j used late bs v
  rcases mem_union.mp used with o|z
  · exact ordinaryPrice branch o late bs v
  exact repair l j z late bs v

#print axioms oneOfRepair
end Leg
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
