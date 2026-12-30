import Uniform2752MarkedBrackets

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

section
variable {X : Type} [DecidableEq X]

/-- A label cannot enter again during the four turns after it is first central. -/
def single_run (C : ℕ → Finset X) : Prop :=
  ∀ i j, i ≤ j → j < 4 → ∀ x ∈ C i, x ∈ C (j+1) → x ∈ C j

theorem flow (C : ℕ → Finset X) (h : single_run C) (n : ℕ) (hn : n ≤ 4) :
    (C 0).card + ((range n).biUnion fun i => C (i+1) \ C i).card =
      (C n).card + ∑ i ∈ range n, (C i \ C (i+1)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have dis : Disjoint (C (n+1) \ C n)
        ((range n).biUnion fun i => C (i+1) \ C i) := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      obtain ⟨i,hi,e⟩ := mem_biUnion.mp hy
      obtain ⟨en,ne⟩ := mem_sdiff.mp hx
      exact ne (h (i+1) n (mem_range.mp hi) hn x (mem_sdiff.mp e).1 en)
    rw [sum_range_succ,range_add_one,biUnion_insert,card_union_of_disjoint dis]
    have l := card_sdiff_add_card_inter (C n) (C (n+1))
    have r := card_sdiff_add_card_inter (C (n+1)) (C n)
    rw [inter_comm] at r
    have prev := ih (by omega)
    omega

end

#print axioms flow
end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
