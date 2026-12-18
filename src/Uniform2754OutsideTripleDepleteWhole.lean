import Uniform2754OutsideTripleDepleteWholeTable
import Uniform2754OutsideTripleRepairPivot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000
theorem wholePay (b p : ℕ) (hb : b < 62) (hp : p ≤ b)
    (progress : wholeFee b p ≠ scale) :
    (∑ e ∈ wholeCandidates b p,(wholeFee (wholeJump e) (b+1):ℚ)) * (41/2048) ≤ wholeFee b p := by
  have z := (wholeTable ⟨b,hb⟩ ⟨p,by omega⟩).resolve_left progress
  change 41 * ((wholeRelevant b).map (wholeDue b p)).sum ≤ 2048 * wholeFee b p at z
  have h := (Nat.mul_le_mul_left 41 (sumList (wholeRelevant b) (wholeDue b p))).trans z
  unfold wholeDue wholeEligible at h
  rw [←sum_filter] at h
  rw [←mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℚ)<2048),mul_comm _ 41,mul_comm _ 2048]
  unfold wholeCandidates
  unfold wholeRelevant at h
  exact_mod_cast h

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- All markers are charged at the full-slot rate. -/
structure WholeBudget (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (Q : ℚ) where
  C : History n → ℚ
  base : ∀ {S L}, Available S L → mass W (realizes k t r L) ≤ C L
  row : ∀ {S L}, Available S L → ∀ e ∈ tokens,
    (∑ i ∈ S,C ((e,i)::L)) ≤ Q/2048 * C L

theorem wholeContinue (nn : ∀ a, 0 ≤ W a) {Q : ℚ} (P : WholeBudget k t r W Q) (hq : Q ≤ 41)
    (b p : ℕ) {S : Finset (Fin n)} {L : History n} (ok : Available S L) (hp : p ≤ b) :
    (scale:ℚ) * mass W (wholePending k t r S L b p) ≤ (wholeFee b p:ℚ) * P.C L := by
  suffices ∀ m, 62 ≤ b+m → (scale:ℚ) * mass W (wholePending k t r S L b p) ≤
      (wholeFee b p:ℚ) * P.C L from this 62 (by omega)
  have close (S : Finset (Fin n)) (L : History n) (ok : Available S L) (b p : ℕ)
      (done : wholeFee b p = scale) :
      (scale:ℚ) * mass W (wholePending k t r S L b p) ≤ (wholeFee b p:ℚ) * P.C L := by
    rw [done]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply le_trans _ (P.base ok)
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i e
      rw [if_pos e.1]
    exact ite_nonneg (nn a) le_rfl
  intro m
  induction m generalizing b p S L with
  | zero =>
    intro h
    exact close S L ok b p (if_neg (by omega))
  | succ m ih =>
    intro h
    by_cases done : wholeFee b p = scale
    · exact close S L ok b p done
    have hb : b < 62 := by
      by_contra e
      exact done (if_neg e)
    have pos : 0 ≤ P.C L := le_trans (sum_nonneg
      (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base ok)
    apply le_trans (mul_le_mul_of_nonneg_left (wholeExpand nn S L b p hb) (Nat.cast_nonneg _))
    apply le_trans _ (mul_le_mul_of_nonneg_right (wholePay b p hb hp done) pos)
    rw [mul_sum,mul_assoc,sum_mul]
    apply sum_le_sum
    intro e he
    obtain ⟨u,⟨_,gt⟩,_⟩ := wholeMem.mp he
    apply le_trans _ (mul_le_mul_of_nonneg_left ((P.row ok e u).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq (by norm_num)) pos)) (Nat.cast_nonneg _))
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    exact ih (wholeJump e) (b+1) (.add ok hi u) (by omega) (by omega)

theorem wholeConditional (nn : ∀ a, 0 ≤ W a) {Q : ℚ} (P : WholeBudget k t r W Q) (hq : Q ≤ 41)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 1/1000 * P.C [] := by
  have x := wholeContinue nn P hq 0 0 .start le_rfl
  have pos : 0 ≤ P.C [] := le_trans (sum_nonneg
    (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base .start)
  have z : (wholeFee 0 0:ℚ) ≤ (scale:ℚ)*(1/1000) := by decide +kernel
  apply le_of_mul_le_mul_left _ (by unfold scale; positivity : (0:ℚ)<scale)
  rw [←mul_assoc]
  refine le_trans ?_ (x.trans (mul_le_mul_of_nonneg_right z pos))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    have v : WholeNeeds k t r a univ 0 0 := by
      intro z _ u
      obtain ⟨e,mem,hit,i,a⟩ := wholeCover h ht hn u
      exact ⟨e,mem,hit,Or.inl rfl,i,mem_univ _,a⟩
    have hx : wholePending k t r univ [] 0 0 a := ⟨by simp [realizes],v⟩
    rw [if_pos hx]
  exact ite_nonneg (nn a) le_rfl


def WholeRates (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (Q : ℚ) :=
  ∀ e ∈ tokens, ∃ p : Fin n → ℚ, (∀ i,0 ≤ p i) ∧ (∑ i,p i) ≤ Q/2048 ∧
    ∀ i, Local k t r W i e (p i)

theorem wholeRepair {Q : ℚ} (nn : ∀ a, 0 ≤ W a)
    (rate : WholeRates k t r W Q) (hq : Q ≤ 41)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 1/1000 * ∑ a,W a := by
  let P : WholeBudget k t r W Q :=
    { C := fun L => mass W (realizes k t r L)
      base := fun _ => le_rfl
      row := by
        intro S L ok e he
        obtain ⟨p,pos,cost,pr⟩ := rate e he
        refine le_trans (sum_le_sum fun i hi => localized ok hi (pr i)) ?_
        rw [←sum_mul]
        exact mul_le_mul_of_nonneg_right
          ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => pos i)).trans cost)
          (sum_nonneg fun a _ => ite_nonneg (nn a) le_rfl) }
  have init : P.C [] = ∑ a,W a := by simp [P,mass,realizes]
  rw [←init]
  exact wholeConditional nn P hq ht hn

#print axioms wholeConditional
#print axioms wholeRepair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
