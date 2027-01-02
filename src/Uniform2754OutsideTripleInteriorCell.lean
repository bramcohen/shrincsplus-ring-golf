import Uniform2754OutsideTripleInteriorFour
import Uniform2754OutsideTripleResidualSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000
section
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

def PrefixPaid (L : History n) (b : ℕ) :=
  ∀ z, z < b → ∃ x ∈ L, WholeHits z x.1

private theorem advance {b : ℕ} {L : History n} {e : Token} (hp : PrefixPaid L b)
    (hit : WholeHits b e) (i : Fin n) : PrefixPaid ((e,i)::L) (wholeJump e) := by
  intro z hz
  by_cases past : z < b
  · obtain ⟨x,m,h⟩ := hp z past
    exact ⟨x,List.mem_cons_of_mem _ m,h⟩
  have l := hit.1
  have u : wholeStart b ≤ wholeStart z := by unfold wholeStart; omega
  exact ⟨(e,i),List.mem_cons_self,show WholeHits z e from ⟨by omega,hz⟩⟩

/-- Rates may depend on the number of already requested tickets and on
the next location. Eligibility can be incorporated by using zero rates. -/
structure InteriorBudget (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ)
    (rate : ℕ → Token → ℚ) where
  C : History n → ℚ
  base : ∀ {S L}, Available S L → mass W (realizes k t r L) ≤ C L
  row : ∀ {S L}, Available S L → ∀ e ∈ tokens,
    (∑ i ∈ S,C ((e,i)::L)) ≤ rate L.length e * C L

/-- A finite dynamic program certificate. No terminal payment is needed
for the length-two or length-three paths. -/
structure InteriorTable (n : ℕ) (rate : ℕ → Token → ℚ) where
  price : ℕ → ℕ → ℕ → ℚ
  nn : ∀ d b p, 0 ≤ price d b p
  close : ∀ d b p, d ≤ n → 4 ≤ d → 62 ≤ b → 1 ≤ price d b p
  step : ∀ d b p, d < n → b < 62 → p ≤ b →
    (∑ e ∈ wholeCandidates b p,price (d+1) (wholeJump e) (b+1) * rate d e) ≤ price d b p

theorem interiorBill {rate : ℕ → Token → ℚ} (P : InteriorBudget k t r W rate)
    (T : InteriorTable n rate) (ht : t ≤ 34) (hn : n ≤ 28) (nn : ∀ a, 0 ≤ W a) :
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
      by_cases stop : 62 ≤ b ∧ 4 ≤ L.length
      · apply le_trans _ ((P.base ok).trans (le_mul_of_one_le_left pos
          (T.close _ _ _ (by omega) stop.2 stop.1)))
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
            · have four := interiorFour h ht u.1 (facts ok).2
                (fun i => paid (1+8*i.val) (by omega))
              omega
            obtain ⟨_,_,_,_,i,hi,_⟩ := u.2 b le_rfl (by omega)
            have := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
            omega
          exact le_rfl
        exact le_rfl
      apply le_trans (wholeExpand un S L b p (by omega))
      apply le_trans _ (mul_le_mul_of_nonneg_right (T.step _ _ _ (by omega) (by omega) hp) pos)
      rw [sum_mul]
      apply sum_le_sum
      intro e he
      obtain ⟨v,hit,_⟩ := wholeMem.mp he
      rw [mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left (P.row ok e v) (T.nn _ _ _))
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      exact ih (m-1) (by omega) _ _ (.add ok hi v) (by rw [card_erase_of_mem hi]; omega)
        (advance paid hit i) hit.2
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
      obtain ⟨e,mem,hit,i,q⟩ := wholeCover rep (by omega) hn u
      exact ⟨e,mem,hit,Or.inl rfl,i,mem_univ _,q⟩
    rw [if_pos pend]
    exact (if_pos h).symm.le
  exact ite_nonneg (un _) le_rfl

#print axioms interiorBill
end

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {a : Bucket n}

/-- Disintegrate the actual occurrence cost by target ticket. -/
def interiorMean (k : Fin 3) (n : ℕ) (G : Ticket → ℚ) :=
  Load.unitCap k * avg G / (Fintype.card (Bucket n):ℚ)

theorem interiorSwap (t : ℕ) (k : Fin 3) (n : ℕ) :
    occurrenceCost (rest t) k n = interiorMean k n
      (fun r => mass (fun _ => 1) (fun a => rest t k n a r)) := by
  simp only [occurrenceCost,interiorMean,avg,mass,Masks.ind,←mul_sum,←sum_div]
  rw [sum_comm]

private theorem interiorPush {G : Ticket → ℚ} {w : ℚ}
    (h : ∀ r, mass (fun _ => 1) (fun a => rest t k n a r) ≤ w * G r) :
    occurrenceCost (rest t) k n ≤ w * interiorMean k n G := by
  rw [interiorSwap,interiorMean,interiorMean]
  rw [← mul_div_assoc,mul_left_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  unfold avg
  rw [←mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)

/-- No charge at loads 1, 2 or 3, without any conditional rate assumption. -/
theorem interiorTiny (ht : t ≤ 34) (hn : n < 4) (k : Fin 3) :
    occurrenceCost (rest t) k n ≤ 0 := by
  suffices occurrenceCost (rest t) k n ≤ 0 * interiorMean k n (fun _ => 1) by simpa
  apply interiorPush
  intro r
  let P : InteriorBudget k t r (fun _ : Bucket n => 1) (fun _ _ => (n:ℚ)) :=
    { C := fun _ => ∑ _ : Bucket n, (1:ℚ)
      base := by
        intro S L ok
        apply sum_le_sum
        intro a _
        split <;> norm_num
      row := by
        intro S L ok e he
        rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => zero_le_one))
        exact_mod_cast (show S.card ≤ n by simpa using card_le_univ S) }
  let T : InteriorTable n (fun _ _ => (n:ℚ)) :=
    { price := fun _ _ _ => 0
      nn := by simp
      close := by intros;omega
      step := by simp }
  exact (interiorBill P T ht (by omega) (fun _ => zero_le_one)).trans (by simp [T])

/-- The same root payment that prices three normalized assignments can
price a sparse extension when the individual requests obey these rates.
No comparison to the physical ordered occurrence itself is assumed. -/
structure InteriorCell (t : ℕ) (k : Fin 3) (n : ℕ) (G : Ticket → ℚ) (w : ℚ) where
  W : Ticket → Bucket n → ℚ
  nn : ∀ r a, 0 ≤ W r a
  paid : ∀ r a, rest t k n a r → 1 ≤ W r a
  rate : Ticket → ℕ → Token → ℚ
  P : ∀ r, InteriorBudget k t r (W r) (rate r)
  T : ∀ r, InteriorTable n (rate r)
  quote : ∀ r, (T r).price 0 0 0 * (P r).C [] ≤ w * G r

theorem interiorCell {G : Ticket → ℚ} {w : ℚ} (H : InteriorCell t k n G w)
    (ht : t ≤ 34) (hn : n ≤ 28) :
    occurrenceCost (rest t) k n ≤ w * interiorMean k n G := by
  apply interiorPush
  intro r
  apply le_trans _ ((interiorBill (H.P r) (H.T r) ht hn (H.nn r)).trans (H.quote r))
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · exact H.paid _ _ ‹_›
  exact le_rfl

#print axioms interiorTiny
#print axioms interiorCell
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
