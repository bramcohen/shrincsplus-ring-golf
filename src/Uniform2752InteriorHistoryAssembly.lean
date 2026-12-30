import Uniform2752InteriorHistorySlices
import Uniform2752InteriorHistoryPairs

/-! Interface between the pointwise slice cover and the full trace
bound. Each block tuple can have its own set of external slices. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)

variable {k : Fin 3} {q : ℕ} {F : Family k q} {c : Case} {g : Program State}

structure Slices (F : Family k q) (c : Case) (g : Program State)
    (u : Program.Trace State 11) (B : Fin 11 → Type) [∀ i, Fintype (B i)] (X : Type) where
  code : Desc k q → Bucket q → Ticket → ∀ i, B i
  w : ∀ i, B i → ℚ
  pos : ∀ i t, 0 ≤ w i t
  localBound : ∀ i, ∑ t, w i t ≤ rowWeight u g i
  active : (∀ i, B i) → Finset X
  draw : (∀ i, B i) → X → Draw q
  cost : (∀ i, B i) → X → ℚ
  cover : ∀ z a r, parts F c u code z a r ≤ ∑ x ∈ active z, draw z x a r
  slices : ∀ z, ∀ x ∈ active z, normalized k (draw z x) ≤ cost z x
  external : ∀ z, ∑ x ∈ active z, cost z x ≤
    (g.init u.1 * g.guard (vert u.1 u.2 (Fin.last 11))) * ∏ i, w i (z i)

theorem blocks_of_slices (data : ∀ u : Program.Trace State 11,
    ∃ (B : Fin 11 → Type) (_ : ∀ i, Fintype (B i)) (X : Type),
      Nonempty (Slices F c g u B X)) : Blocks F c g := by
  intro u
  obtain ⟨B,fin,X,⟨s⟩⟩ := data u
  refine ⟨(∀ i, B i),inferInstance,B,fin,s.code,id,s.w,s.pos,s.localBound,?_⟩
  intro z
  have h : portion F c u s.code z ≤ ∑ x ∈ s.active z, s.cost z x :=
    normalized_cover (s.cover z) (s.slices z)
  rw [sum_eq_single_of_mem z (mem_filter.mpr ⟨mem_univ _,rfl⟩) (fun j hj ne =>
    (ne (mem_filter.mp hj).2).elim)]
  exact h.trans (s.external z)

#print axioms blocks_of_slices
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
