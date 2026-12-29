import Mathlib

/-! Number distinct sites by increasing weight, allowing ties.
Every multiplicity in the list counts the corresponding fiber. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
open Finset
open scoped Classical
set_option autoImplicit false

variable {X : Type} (w : X → ℕ) (S : Finset X)

theorem sorted_list : ∃ l : List X, l.Nodup ∧ l.toFinset = S ∧
    (l.map w).Pairwise (· ≤ ·) := by
  let cmp := fun a b => decide (w a ≤ w b)
  let l := S.toList.mergeSort cmp
  have perm : l.Perm S.toList := List.mergeSort_perm _ _
  refine ⟨l,perm.nodup_iff.mpr (nodup_toList _),by ext x; simp [perm.mem_iff],?_⟩
  rw [List.pairwise_map]
  have tr : ∀ a b c, cmp a b → cmp b c → cmp a c := by
    simp only [cmp,decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have total : ∀ a b, cmp a b || cmp b a := by
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
    exact fun a b => le_total _ _
  simpa only [cmp,decide_eq_true_eq] using List.pairwise_mergeSort tr total S.toList

theorem sorted_index (ne : S.Nonempty) :
    ∃ x : ℕ → X, Set.InjOn x ↑(range S.card) ∧ (range S.card).image x = S ∧
      ((List.range S.card).map (w ∘ x)).Pairwise (· ≤ ·) := by
  obtain ⟨l,nd,eq,sorted⟩ := sorted_list w S
  obtain ⟨a,_⟩ := ne
  let x := fun i => l.getD i a
  have card : S.card = l.length := by rw [← eq,List.toFinset_card_of_nodup nd]
  have get (i : ℕ) (h : i < l.length) : x i = l[i] := by
    exact List.getD_eq_getElem _ _ h
  have listEq : (List.range S.card).map x = l := by
    apply List.ext_getElem
    · simp [card]
    intro i hi hj
    simp [get i hj]
  refine ⟨x,?_,?_,?_⟩
  · intro i hi j hj e
    rw [card] at hi hj
    rw [get i (mem_range.mp hi),get j (mem_range.mp hj)] at e
    exact (nd.getElem_inj_iff).mp e
  · have e : ((List.range S.card).map x).toFinset = S := by rw [listEq,eq]
    refine Eq.trans ?_ e
    ext y
    simp
  rw [← List.map_map,listEq]
  exact sorted

#print axioms sorted_index
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
