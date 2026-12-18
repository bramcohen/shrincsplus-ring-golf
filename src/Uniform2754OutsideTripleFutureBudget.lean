import Uniform2754OutsideTripleFutureProbe
import Uniform2754OutsideTripleRepairPivot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Future
open Finset Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000
theorem wholePay (b p : ℕ) (hb : b < 62) (hp : p ≤ b)
    (progress : fee b p ≠ scale) :
    (∑ e ∈ wholeCandidates b p,(mult e:ℚ) * (fee (wholeJump e) (b+1):ℚ)) * (28/2047) ≤ fee b p := by
  have z := (wholeTable ⟨b,hb⟩ ⟨p,by omega⟩).resolve_left progress
  change 28 * ((wholeRelevant b).map (wholeDue b p)).sum ≤ 2047 * fee b p at z
  have h := (Nat.mul_le_mul_left 28 (sumList (wholeRelevant b) (wholeDue b p))).trans z
  unfold wholeDue at h
  rw [←sum_filter] at h
  rw [←mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℚ)<2047),mul_comm _ 28,mul_comm _ 2047]
  unfold wholeCandidates
  unfold wholeRelevant at h
  exact_mod_cast h

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- All markers are charged at the full-slot rate. -/
structure WholeBudget (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (Q : ℚ) where
  C : History n → ℚ
  base : ∀ {S L}, Available S L → mass W (seen k t r L) ≤ C L
  row : ∀ {S L}, Available S L → ∀ e ∈ short,
    (∑ i ∈ S,C ((e,i)::L)) ≤ (mult e:ℚ) * (Q/2047 * C L)

theorem wholeContinue (nn : ∀ a, 0 ≤ W a) {Q : ℚ} (P : WholeBudget k t r W Q) (hq : Q ≤ 28)
    (b p : ℕ) {S : Finset (Fin n)} {L : History n} (ok : Available S L) (hp : p ≤ b) :
    (scale:ℚ) * mass W (wholePending k t r S L b p) ≤ (fee b p:ℚ) * P.C L := by
  suffices ∀ m, 62 ≤ b+m → (scale:ℚ) * mass W (wholePending k t r S L b p) ≤
      (fee b p:ℚ) * P.C L from this 62 (by omega)
  have close (S : Finset (Fin n)) (L : History n) (ok : Available S L) (b p : ℕ)
      (done : fee b p = scale) :
      (scale:ℚ) * mass W (wholePending k t r S L b p) ≤ (fee b p:ℚ) * P.C L := by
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
    by_cases done : fee b p = scale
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
    rw [mul_comm (mult e:ℚ),mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((P.row ok e u).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hq (by norm_num)) pos) (Nat.cast_nonneg _))) (Nat.cast_nonneg _))
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    exact ih (wholeJump e) (b+1) (.add ok hi (original u)) (by omega) (by omega)

theorem wholeConditional (nn : ∀ a, 0 ≤ W a) {Q : ℚ} (P : WholeBudget k t r W Q) (hq : Q ≤ 28)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 1/3700 * P.C [] := by
  have x := wholeContinue nn P hq 0 0 .start le_rfl
  have pos : 0 ≤ P.C [] := le_trans (sum_nonneg
    (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base .start)
  have z : (fee 0 0:ℚ) ≤ (scale:ℚ)*(1/3700) := by decide +kernel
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
      obtain ⟨u,v⟩ := project mem hit
      exact ⟨group e,u,v,Or.inl rfl,i,mem_univ _,e,mem,rfl,a⟩
    have hx : wholePending k t r univ [] 0 0 a := ⟨by simp [seen],v⟩
    rw [if_pos hx]
  exact ite_nonneg (nn a) le_rfl


open Function
private theorem unused {S : Finset (Fin n)} {L : History n} (ok : Available S L)
    {i : Fin n} (hi : i ∈ S) : ∀ z ∈ L, z.2 ≠ i := by
  induction ok with
  | start => simp
  | add _ _ _ ih =>
    intro z h
    rcases List.mem_cons.mp h with rfl|l
    · exact (mem_erase.mp hi).1.symm
    exact ih (mem_erase.mp hi).2 _ l

def Local (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ)
    (i : Fin n) (e : Token) (ρ : ℚ) :=
  ∀ a, (∑ x, if present k t r e x then W (update a i x) else 0) ≤
    ρ * ∑ x, W (update a i x)

theorem localized {S : Finset (Fin n)} {L : History n} (ok : Available S L)
    {i : Fin n} (hi : i ∈ S) {e : Token} {ρ : ℚ} (rate : Local k t r W i e ρ) :
    mass W (seen k t r ((e,i)::L)) ≤ ρ * mass W (seen k t r L) := by
  unfold mass
  apply pivot_bound _ _ i
  intro a
  have stable (x : Ticket) : seen k t r L (update a i x) ↔ seen k t r L a := by
    unfold seen
    exact forall_congr' fun z => forall_congr' fun hz => by rw [update_of_ne (unused ok hi z hz)]
  have extn (x : Ticket) :
      seen k t r ((e,i)::L) (update a i x) ↔ present k t r e x ∧ seen k t r L a := by
    rw [←stable x]
    simp [seen]
  by_cases h : seen k t r L a
  · simpa only [extn,stable,h,and_true,if_true] using rate a
  simp only [extn,stable,h,and_false,if_false,sum_const_zero,mul_zero,le_refl]


theorem groupedRepair (nn : ∀ a,0 ≤ W a)
    (rates : ∀ i, ∀ e ∈ short, Local k t r W i e ((mult e:ℚ)/2047))
    (ht : t<44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 1/3700 * ∑ a,W a := by
  let P : WholeBudget k t r W 28 :=
    { C := fun L => mass W (seen k t r L)
      base := fun _ => le_rfl
      row := by
        intro S L ok e he
        refine le_trans (sum_le_sum fun i hi => localized ok hi (rates i e he)) ?_
        rw [sum_const,nsmul_eq_mul,←mul_assoc,←mul_assoc]
        have bound : S.card ≤ 28 := le_trans (by simpa using card_le_univ S : S.card ≤ n) hn
        apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun a _ => ite_nonneg (nn a) le_rfl)
        have h : (S.card:ℚ) ≤ 28 := by exact_mod_cast bound
        exact (mul_le_mul_of_nonneg_right h (by positivity : (0:ℚ) ≤ mult e / (2047:ℚ))).trans
          (le_of_eq (by ring)) }
  have init : P.C [] = ∑ a,W a := by simp [P,mass,seen]
  rw [←init]
  exact wholeConditional nn P le_rfl ht hn

#print axioms groupedRepair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Future
