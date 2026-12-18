import Uniform2754OutsideTripleInteriorGrouped
import Uniform2754OutsideTripleInteriorNarrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Narrow
open Finset Contacts Batch Interior.Schedule
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {a : Bucket n}
variable {W : Bucket n → ℚ}

private theorem facts {S : Finset (Fin n)} {L : History n} (ok : Available S L) :
    S.card+L.length = n ∧ ∀ x ∈ L, x.1 ∈ tokens := by
  induction ok with
  | start => simp
  | @add S L i e h m u ih =>
    refine ⟨?_,?_⟩
    · rw [card_erase_of_mem m,List.length_cons]
      have := card_pos.mpr (show S.Nonempty from ⟨i,m⟩)
      omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · exact u
    exact ih.2 x mem

private theorem advance {b : ℕ} {L : History n} {e : Token} (hp : PrefixPaid L b)
    (hit : WholeHits b e) (i : Fin n) : PrefixPaid ((e,i)::L) (wholeJump e) := by
  intro z hz
  by_cases past : z < b
  · obtain ⟨x,m,h⟩ := hp z past
    exact ⟨x,List.mem_cons_of_mem _ m,h⟩
  have l := hit.1
  have u : wholeStart b ≤ wholeStart z := by unfold wholeStart; omega
  exact ⟨(e,i),List.mem_cons_self,show WholeHits z e from ⟨by omega,hz⟩⟩

structure GroupBudget (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) where
  C : History n → ℚ
  base : ∀ {S L}, Available S L → mass W (realizes k t r L) ≤ C L
  row : ∀ {S L}, Available S L → ∀ {c l E}, Cluster t c l E →
    (∑ e∈E,∑ i∈S,C ((e,i)::L)) ≤ rate n t L.length (c,0) * C L

structure GroupTable (n t : ℕ) where
  price : ℕ → ℕ → ℕ → ℚ
  nn : ∀ d b p, 0 ≤ price d b p
  close : ∀ d b p, d ≤ n → 4 ≤ d → 62 ≤ b → 1 ≤ price d b p
  step : ∀ d b p, d < n → b < 62 → p ≤ b →
    1 ≤ price d b p ∨
    ∀ (A : ℚ) (g : Token → ℚ), 0 ≤ A → (∀ e ∈ tokens, 0 ≤ g e) →
      (∀ {c l E}, Cluster t c l E → (∑ e∈E,g e) ≤ rate n t d (c,0) * A) →
      (∑ e∈wholeCandidates (width n t) b p,price (d+1) (wholeJump e) (b+1) * g e) ≤ price d b p * A

theorem groupBill (P : GroupBudget k t r W)
    (T : GroupTable n t) (ht : t ≤ 27) (hn : n ≤ 28) (nn : ∀ a, 0 ≤ W a) :
    mass W (fun a => rest t k n a r) ≤ T.price 0 0 0 * P.C [] := by
  let U := fun a => if rest t k n a r then W a else 0
  have un : ∀ a, 0 ≤ U a := fun a => ite_nonneg (nn a) le_rfl
  have aux (m b p : ℕ) {S : Finset (Fin n)} {L : History n} (ok : Available S L)
      (lb : S.card ≤ m) (paid : PrefixPaid L b) (hp : p ≤ b) :
      mass U (wholePending k t r S L b p) ≤ T.price L.length b p * P.C L := by
    induction m using Nat.strong_induction_on generalizing b p S L with
    | h m ih =>
      have size := (facts ok).1
      have pos : 0 ≤ P.C L := le_trans (sum_nonneg
        (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base ok)
      by_cases stop : 1 ≤ T.price L.length b p
      · apply le_trans _ ((P.base ok).trans (le_mul_of_one_le_left pos
          stop))
        unfold mass
        apply sum_le_sum
        intro a _
        split
        · rename_i u
          rw [if_pos u.1]
          dsimp [U]
          split
          · exact le_rfl
          exact nn a
        exact ite_nonneg (nn a) le_rfl
      by_cases done : 62 ≤ b ∨ S.card=0
      · apply le_trans _ (mul_nonneg (T.nn _ _ _) pos)
        apply sum_nonpos
        intro a _
        split
        · rename_i u
          dsimp [U]
          split
          · rename_i h
            by_cases endp : 62 ≤ b
            · have four := interiorFour h (by omega) u.1 (facts ok).2
                (fun i => paid (1+8*i.val) (by omega))
              exact False.elim (stop (T.close _ _ _ (by omega) four endp))
            obtain ⟨_,_,_,_,i,hi,_⟩ := u.2 b le_rfl (by omega)
            have := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
            omega
          exact le_rfl
        exact le_rfl
      apply le_trans (wholeExpand un S L b p (by omega))
      have gn (e : Token) (he : e ∈ tokens) : 0 ≤ ∑ i∈S,P.C ((e,i)::L) := by
        apply sum_nonneg
        intro i hi
        exact le_trans (sum_nonneg (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base (.add ok hi he))
      have step := (T.step L.length b p (by omega) (by omega) hp).resolve_left stop
      apply le_trans _ (step _ _ pos gn (P.row ok))
      apply sum_le_sum
      intro e he
      obtain ⟨v,hit,_⟩ := wholeMem.mp he
      have le : width n t ≤ 37 := (testCheck ⟨n,by omega⟩ ⟨t,by omega⟩).1
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      exact ih (m-1) (by omega) _ _ (.add ok hi v) (by rw [card_erase_of_mem hi]; omega)
        (advance paid (wide le hit) i) hit.2
  apply le_trans _ (aux n 0 0 .start (by simp) (by intro z hz;omega) le_rfl)
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    have d := h.1
    have rep : repair t k n a r := ⟨d.1.1 _ d.2.1,d.2.2.1⟩
    have pend : wholePending k t r univ [] 0 0 a := by
      refine ⟨by simp [realizes],?_⟩
      intro z _ u
      obtain ⟨e,mem,hit,i,q⟩ := wholeCover rep ht hn u
      exact ⟨e,mem,hit,Or.inl rfl,i,mem_univ _,q⟩
    rw [if_pos pend]
    exact (if_pos h).symm.le
  exact ite_nonneg (un _) le_rfl

#print axioms groupBill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Narrow
