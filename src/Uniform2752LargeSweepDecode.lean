import Uniform2752LargeSweepSplit

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Edges from U cannot go to U or the older sites in W. This includes the guard case
when all guard witnesses are in the downstream set R. -/
def outward (E : X → X → Prop) (U W : Finset X) :=
  ∀ x ∈ U, ∀ y ∈ W, ¬ E x y

theorem no_local {E : X → X → Prop} {A U W R : Finset X} {f : X → Option X}
    (ok : admissible E (A ∪ U) (W ∪ R) f) (out : outward E U W)
    (y : X) (hy : y ∉ R ∨ y ∈ W) : keep U (f y) = none := by
  cases eq : keep U (f y) with
  | none => rfl
  | some x =>
    obtain ⟨src,hx⟩ := (keep_iff _ _ _).mp eq
    obtain ⟨_,mem,e⟩ := ok.2 y x src
    have hu : y ∈ W := hy.elim (fun h => (mem_union.mp mem).resolve_right h) id
    exact False.elim (out x hx y hu e)

def merge (R : Finset X) (g : R → Option X) (h : X → Option X) (y : X) :=
  if hy : y ∈ R then (g ⟨y,hy⟩).or (h y) else h y

theorem recover_matching {E : X → X → Prop} {A U W R : Finset X} {f : X → Option X}
    (ok : admissible E (A ∪ U) (W ∪ R) f) (out : outward E U W) :
    merge R (newest U R f) (earlier U f) = f := by
  funext y
  unfold merge
  split
  · simp only [newest,earlier]
    cases eq : f y with
    | none => rfl
    | some x =>
      by_cases hx : x ∈ U <;> simp [keep,hx]
  · rename_i h
    exact if_pos (no_local ok out y (.inl h))

theorem tails_newest (U R : Finset X) (f : X → Option X) :
    tails (newest U R f) ⊆ U := by
  classical
  intro x hx
  obtain ⟨y,eq⟩ := (mem_filter.mp hx).2
  exact ((keep_iff _ _ _).mp eq).2

#print axioms recover_matching
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
