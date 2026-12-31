import Uniform2752InteriorBandSieveComplete

/-! Reassemble independently checked column queues. See InterleaveJoin2752. -/
namespace Uniform2752InteriorBandSieveComplete
variable {π : Type} [BEq π] [LawfulBEq π]

theorem joinInterleave (cf : List Nat → Nat) (pf : List Nat → π)
    (ps qs : List (List Nat)) (A B C : List (List (List Nat × π)))
    (ha : interleave cf pf ps A = true)
    (hb : interleave cf pf qs B = true)
    (la : A.length = 21) (lb : B.length = 21) (lc : C.length = 21)
    (rows : ∀ i : Fin 21, C.getD i.val [] = A.getD i.val [] ++ B.getD i.val []) :
    interleave cf pf (ps ++ qs) C = true := by
  induction ps generalizing A C with
  | nil =>
    simp only [interleave,List.all_eq_true,List.isEmpty_iff] at ha
    have eq : C = B := by
      apply List.ext_getElem (lc.trans lb.symm)
      intro i ci bi
      have ai : i < A.length := by omega
      have h := rows ⟨i,by omega⟩
      simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ci,
        List.getElem?_eq_getElem ai,List.getElem?_eq_getElem bi,Option.getD_some,
        ha _ (List.getElem_mem ai),List.nil_append] at h
      exact h
    rw [eq,List.nil_append]
    exact hb
  | cons p ps ih =>
    unfold interleave at ha
    split at ha
    · rename_i x rest lookup
      rw [Bool.and_eq_true] at ha
      have lt := lt_of_getD_ne A (cf p) x rest lookup
      have h : C.getD (cf p) [] = x :: (rest ++ B.getD (cf p) []) := by
        have e := rows ⟨cf p,by omega⟩
        change C.getD (cf p) [] = A.getD (cf p) [] ++ B.getD (cf p) [] at e
        rw [e,lookup,List.cons_append]
      rw [List.cons_append,interleave,h]
      rw [Bool.and_eq_true]
      refine ⟨ha.1,ih _ _ ha.2 (by rw [List.length_set,la])
        (by rw [List.length_set,lc]) ?_⟩
      intro i
      by_cases eq : cf p = i.val
      · rw [← eq,getD_set_eq _ _ _ (by omega),getD_set_eq _ _ _ lt]
      · rw [getD_set_ne _ _ _ _ eq,getD_set_ne _ _ _ _ eq]
        exact rows i
    · contradiction

#print axioms joinInterleave
end Uniform2752InteriorBandSieveComplete
