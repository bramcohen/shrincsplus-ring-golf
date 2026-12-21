import Uniform2754IncompleteSideOrdered
namespace Uniform2754.SideEval.Wide

theorem orderedTrim (hi : Nat) (xs : Live) (h : Ordered start xs) :
    Ordered start (trim hi xs) := by
  induction xs with
  | nil => exact h
  | cons y xs ih =>
    obtain ⟨b,z⟩ := y
    rw [trim,bleIf]
    split
    · exact h
    exact ih (List.pairwise_cons.mp h).2

theorem inTrim (u : Nat × Items) (hi : Nat) (xs : Live)
    (h : Ordered start xs) :
    u ∈ trim hi xs ↔ u ∈ xs ∧ start u.1 ≤ hi := by
  induction xs with
  | nil => simp [trim]
  | cons y xs ih =>
    obtain ⟨b,z⟩ := y
    obtain ⟨all,tail⟩ := List.pairwise_cons.mp h
    rw [trim,bleIf]
    split
    · rename_i le
      refine ⟨fun hu => ⟨hu,?_⟩, fun hu => hu.1⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact le
      exact Nat.le_trans (all u hu) le
    rename_i gt
    rw [ih tail]
    constructor
    · exact fun hu => ⟨List.mem_cons_of_mem _ hu.1,hu.2⟩
    rintro ⟨hu,le⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact False.elim (gt le)
    exact ⟨hu,le⟩

theorem collectOrdered (stride r lo hi : Nat) (xs : Live) (h : Ordered start xs) :
    Ordered id (collect stride r lo hi xs) ∧
      ∀ e ∈ collect stride r lo hi xs, ∃ u ∈ xs, e.1 = start u.1 := by
  induction xs with
  | nil => simp [collect,Ordered]
  | cons y xs ih =>
    obtain ⟨b,z⟩ := y
    obtain ⟨all,tail⟩ := List.pairwise_cons.mp h
    obtain ⟨sorted,sub⟩ := ih tail
    rw [collect,bleIf]
    split
    · constructor
      · refine List.pairwise_cons.mpr ⟨?_,sorted⟩
        intro e he
        obtain ⟨u,hu,equ⟩ := sub e he
        exact equ ▸ all u hu
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨(b,z),by simp,rfl⟩
      obtain ⟨u,hu,equ⟩ := sub e he
      exact ⟨u,List.mem_cons_of_mem _ hu,equ⟩
    simp [Ordered]

#print axioms inTrim
#print axioms collectOrdered
end Uniform2754.SideEval.Wide
