import Uniform2754HighSourceOrderedEventCoverDedupe
/-!
Size of the deduped cell set (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.

`card_cellSet_le`     : `(cellSet L).card ≤ ∑ d, (L d).length`.
`card_cellSet_le_of_bound` : if every list has length at most `n`, then `(cellSet L).card ≤ Fintype.card D * n`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open scoped Classical
noncomputable section

attribute [local instance] cellDecEq

theorem card_cellSet_le {D : Type} [Fintype D] (L : D → List Contacts.Cell) :
    (cellSet L).card ≤ ∑ d, (L d).length := by
  unfold cellSet
  refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun d _ => ?_)
  exact List.toFinset_card_le (L d)

theorem card_cellSet_le_of_bound {D : Type} [Fintype D] (L : D → List Contacts.Cell) {n : ℕ}
    (h : ∀ d, (L d).length ≤ n) : (cellSet L).card ≤ Fintype.card D * n := by
  refine le_trans (card_cellSet_le L) ?_
  calc ∑ d, (L d).length ≤ ∑ _d : D, n := Finset.sum_le_sum fun d _ => h d
    _ = Fintype.card D * n := by simp

#print axioms card_cellSet_le
#print axioms card_cellSet_le_of_bound
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
