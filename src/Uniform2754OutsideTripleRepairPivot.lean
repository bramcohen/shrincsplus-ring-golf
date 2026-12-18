import Uniform2754OutsideTripleRepairBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

private theorem pivot (g : (I → A) → ℚ) (i : I) :
    (∑ a : I → A, ∑ x : A, g (update a i x)) =
    (Fintype.card A : ℚ) * ∑ a, g a := by
  let f : ((I → A) × A) → ((I → A) × A) := fun z => (update z.1 i z.2,z.1 i)
  have inv : Involutive f := by
    rintro ⟨a,x⟩
    simp [f]
  have e := Equiv.sum_comp (Function.Involutive.toPerm f inv) (fun z => g z.1)
  change (∑ z : (I → A) × A, g (update z.1 i z.2)) = ∑ z : (I → A) × A, g z.1 at e
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum] at e
  exact e

theorem pivot_bound [Nonempty A] (g f : (I → A) → ℚ) (i : I) (ρ : ℚ)
    (rate : ∀ a, (∑ x, g (update a i x)) ≤ ρ * ∑ x, f (update a i x)) :
    (∑ a, g a) ≤ ρ * ∑ a, f a := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr Fintype.card_pos : (0:ℚ)<Fintype.card A)
  rw [←pivot g i,mul_left_comm,←pivot f i,mul_sum]
  exact sum_le_sum (fun a _ => rate a)
end

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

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
  ∀ a, (∑ x, if At k t r e x then W (update a i x) else 0) ≤
    ρ * ∑ x, W (update a i x)

theorem localized {S : Finset (Fin n)} {L : History n} (ok : Available S L)
    {i : Fin n} (hi : i ∈ S) {e : Token} {ρ : ℚ} (rate : Local k t r W i e ρ) :
    mass W (realizes k t r ((e,i)::L)) ≤ ρ * mass W (realizes k t r L) := by
  unfold mass
  apply pivot_bound _ _ i
  intro a
  have stable (x : Ticket) : realizes k t r L (update a i x) ↔ realizes k t r L a := by
    unfold realizes
    exact forall_congr' fun z => forall_congr' fun hz => by rw [update_of_ne (unused ok hi z hz)]
  have extn (x : Ticket) :
      realizes k t r ((e,i)::L) (update a i x) ↔ At k t r e x ∧ realizes k t r L a := by
    rw [←stable x]
    simp [realizes]
  by_cases h : realizes k t r L a
  · simpa only [extn,stable,h,and_true,if_true] using rate a
  simp only [extn,stable,h,and_false,if_false,sum_const_zero,mul_zero,le_refl]

def localBand {lo hi : ℕ} {ρ : ℚ} (nn : ∀ a, 0 ≤ W a) (pos : 0 ≤ ρ)
    (limit : n*ρ ≤ 30/2048)
    (rate : ∀ i, ∀ e ∈ tokens, ∀ b, lo ≤ b → b < hi → Hits b e → Local k t r W i e ρ) :
    Band k t r W lo hi where
  C L := mass W (realizes k t r L)
  base _ := le_rfl
  row {S L} ok e u b l h hit := by
    refine le_trans (sum_le_sum fun i hi => localized ok hi (rate i e u b l h hit)) ?_
    rw [sum_const,nsmul_eq_mul,←mul_assoc]
    have bound : S.card ≤ n := by simpa using card_le_univ S
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) pos).trans limit)
      (sum_nonneg fun a _ => ite_nonneg (nn a) le_rfl)

#print axioms localBand
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
