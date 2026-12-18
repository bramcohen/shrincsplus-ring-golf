import Uniform2754OrdinaryHistoryProbeOwnerRelabel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

theorem axes {A : Type} {n : ℕ} (s : Fin (n+1) → Finset A)
    (f : (Fin (n+1) → A) → ℚ) :
    (∑ x ∈ Fintype.piFinset s,f x) =
      ∑ a ∈ s 0,∑ y ∈ Fintype.piFinset (fun i : Fin n => s i.succ),
        f (Fin.cons a y) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
  let m := s 0 ×ˢ Fintype.piFinset (fun i : Fin n => s i.succ)
  have valid (v : A × (Fin n → A)) : e v ∈ Fintype.piFinset s ↔ v ∈ m := by
    rw [Fintype.mem_piFinset,Fin.forall_fin_succ,mem_product,Fintype.mem_piFinset]
    simp only [e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
  have same : Fintype.piFinset s = m.map e.toEmbedding := by
    ext x
    rw [mem_map]
    exact ⟨fun h => ⟨e.symm x,(valid _).mp (by simpa using h),e.apply_symm_apply x⟩,
      by rintro ⟨v,h,rfl⟩;exact (valid v).mpr h⟩
  rw [same,sum_map,sum_product] <;> rfl

theorem noAxes {A : Type} (s : Fin 0 → Finset A) :
    Fintype.piFinset s = {fun i => Fin.elim0 i} := by
  ext x
  rw [Fintype.mem_piFinset,mem_singleton]
  exact ⟨fun _ => funext fun i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩

#print axioms axes
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
