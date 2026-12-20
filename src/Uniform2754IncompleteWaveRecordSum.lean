import Uniform2754IncompleteWaveKey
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
open _root_.Uniform2754.IncompleteSlots (groupOf)
open _root_.Uniform2754.IncompleteBlockFold (Mon)

variable {ι : Type}

theorem recordLe (B lo hi : ℕ) (pen : ℚ≥0) (good : Bool) (m a : ℕ)
    (v : Mon) (mem : v ∈ (groupOf capacity28 B 28 29 lo hi pen).mons good m a)
    (H E F L : Finset (Fin n)) (he : E.card = v.e) (hf : F.card = v.j-v.e)
    (A : Finset ι) (z : ι → Slip n) (R U : ι → Finset (Fin n))
    (valid : ∀ j ∈ A, z j ∈ (repairs capacity28 B 28 pen good m a).slips H ∧
      (z j).part true = E ∧ (z j).part false = F ∧
      R j ∈ (z j).names.powersetCard v.l ∧ U j ⊆ L)
    (p : ι → ℚ≥0) (q : Finset (Fin n) → ℚ≥0)
    (bound : ∀ C ⊆ A, ∀ s r u, (∀ j ∈ C, z j = s ∧ R j = r ∧ U j = u) →
      ∑ j ∈ C, p j ≤ s.fixed r * q u) :
    ∑ j ∈ A, p j ≤ repairMass v * ∑ u ∈ L.powerset, q u := by
  refine le_trans ?_ (mul_le_mul' (fixedSlipsLe capacity28 B 28 29 lo hi pen good m a
    v mem H E F he hf) le_rfl)
  rw [sum_mul]
  refine byKey A _ z p _ (fun j hj => (valid j hj).1) ?_
  intro s _ C sub same
  split
  · rw [sum_mul]
    refine byKey C _ R p _ ?_ ?_
    · intro j hj
      simpa only [same j hj] using (valid j (sub hj)).2.2.2.1
    intro r _ D sub' same'
    rw [mul_sum]
    refine byKey D _ U p _ (fun j hj =>
      mem_powerset.mpr (valid j (sub (sub' hj))).2.2.2.2) ?_
    intro u _ I sub'' same''
    exact bound I (Subset.trans sub'' (Subset.trans sub' sub)) s r u fun j hj =>
      ⟨same j (sub' (sub'' hj)),same' j (sub'' hj),same'' j hj⟩
  · rename_i h
    have empty : C = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨_,e,f,_⟩ := valid j (sub hj)
      rw [same j hj] at e f
      exact h ⟨e,f⟩
    rw [empty,sum_empty]
    exact zero_le

#print axioms recordLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
