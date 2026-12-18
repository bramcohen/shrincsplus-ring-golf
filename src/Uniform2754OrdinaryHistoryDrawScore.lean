import Uniform2754OrdinaryHistoryDrawRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
open Full2754.Positive (stripHit stripOffsets)

variable {X : Type} {p : X → Path} {w : Path} {Z L : Finset X}
  {u j n : ℕ} {key : X → Fin u} {v : Status} {N : ℚ} {d : Fin 4} {far : Bool}

theorem acrossDepth {a : Path} (h : scoreHit a w d far n) :
    ∃ j ∈ depths far n, ∃ x ∈ allowed far j n,x < size j ∧ markAt a w (28+d.val) j x := by
  unfold scoreHit at h
  cases far with
  | true =>
    rw [if_pos rfl] at h
    obtain ⟨j,l,r,x,s,t,m,eq⟩ := h
    have mem : x ∈ allowed true j n :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,t⟩,eq⟩
    exact ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨l,r⟩,x,mem⟩,x,mem,t,m⟩
  | false =>
    rw [if_neg (by decide : ¬false = true)] at h
    obtain ⟨j,l,r,x,m,t,eq⟩ := h
    have mem : x ∈ allowed false j n :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨m.1,t⟩,eq.symm⟩
    exact ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨l,r⟩,x,mem⟩,x,mem,t,m⟩

theorem scoreInput (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w Z 7 N v) (sub : L ⊆ Z)
    (group : ∀ a ∈ L,scoreHit (p a) w d far n)
    (o : Option Wide.Ticket) (hit : ∀ t,o=some t → ∀ a ∈ L,t.keeps 32 (p a) w) :
    Input p w L .pending (fun y => N * scoreRate u v d far n o y) := by
  let sets := fun j => L.filter fun a =>
    ∃ x ∈ allowed far j n,x < size j ∧ markAt (p a) w (28+d.val) j x
  let W := fun j y => N * chain (28+d.val) j (allowed far j n)
    (startCost u 7 (28+d.val) j v) o y
  simp only [scoreRate,mul_sum]
  refine unionInput (A:=depths far n) sets W ?_ ?_
  · intro a ha
    obtain ⟨j,hj,h⟩ := acrossDepth (group a ha)
    exact ⟨j,hj,mem_filter.mpr ⟨ha,h⟩⟩
  intro j hj
  have small := (mem_Icc.mp (mem_filter.mp hj).1).2
  exact reachInput (d:=d) (D:=allowed far j n) hu hw old ((filter_subset _ _).trans sub)
    small (fun a ha => (mem_filter.mp ha).2) o (fun t ht a ha => hit t ht a (mem_filter.mp ha).1)

#print axioms scoreInput
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
