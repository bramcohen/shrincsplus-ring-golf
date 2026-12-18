import Uniform2754OutsideTripleExceptionChain
import Uniform2754OutsideTripleExceptionPin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

structure SkipBudget where
  fee : ℕ → ℕ → ℕ → ℕ
  pay : ∀ m b p, m ≤ 4 → b < 40 → p ≤ b → fee m b p ≠ scale →
    (∑ e ∈ denseCandidates b p,(fee m (denseJump e) (b+1):ℚ)) * (30/2048) ≤ fee m b p
  skip : ∀ m b p, m < 4 → b < 40 → p ≤ b → fee (m+1) b p ≠ scale →
    fee m (b+4) p ≤ fee (m+1) b p
  stop : ∀ m b p, 40 ≤ b → fee m b p = scale
  initial : ∀ m, 2 ≤ m → m ≤ 4 → 64 * fee m 0 0 ≤ m * scale

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}
    {v : Bucket n} {F : Finset (Fin n)}

def Apart (k : Fin 3) (t : ℕ) (r : Ticket) (v : Bucket n) (F : Finset (Fin n)) :=
  ∀ i ∈ F, ∀ b z, b < 40 → z < 40 → b+4 ≤ z →
    Blocked k t r (v i) b → ¬ Blocked k t r (v i) z

theorem omitContinue (D : SkipBudget) (nn : ∀ a, 0 ≤ W a) (apart : Apart k t r v F)
    (row : ∀ {S L}, Available S L → ∀ e ∈ tokens, lower e < 512 →
      (∑ i ∈ S \ F, mass W (realizes k t r ((e,i)::L))) ≤
        30/2048 * mass W (realizes k t r L))
    (b p : ℕ) {S : Finset (Fin n)} {L : History n} (ok : Available S L) (hp : p ≤ b)
    (B : Finset (Fin n)) (sub : B ⊆ F) (size : B.card ≤ 4) :
    (scale:ℚ) * mass W (omitPending v F B k t r S L b p) ≤
    (D.fee B.card b p:ℚ) * mass W (realizes k t r L) := by
  suffices ∀ m, 40 ≤ b+m → (scale:ℚ) * mass W (omitPending v F B k t r S L b p) ≤
      (D.fee B.card b p:ℚ) * mass W (realizes k t r L) from this 40 (by omega)
  intro m
  induction m generalizing b p S L B with
  | zero =>
    intro h
    have w : D.fee B.card b p = scale := D.stop _ _ _ (by omega)
    rw [w]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i e; rw [if_pos e.1]
    exact ite_nonneg (nn a) le_rfl
  | succ m ih =>
    intro h
    by_cases done : D.fee B.card b p = scale
    · rw [done]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      unfold mass
      apply sum_le_sum
      intro a _
      split
      · rename_i e; rw [if_pos e.1]
      exact ite_nonneg (nn a) le_rfl
    have hb : b < 40 := by
      by_contra e
      exact done (D.stop _ _ _ (by omega))
    have pos : 0 ≤ mass W (realizes k t r L) := sum_nonneg
      (fun a _ => ite_nonneg (nn a) le_rfl)
    by_cases clean : Clear k t r v B b
    · apply le_trans (mul_le_mul_of_nonneg_left (omitExpand nn S L b p hb clean) (Nat.cast_nonneg _))
      apply le_trans _ (mul_le_mul_of_nonneg_right (D.pay B.card b p size hb hp done) pos)
      rw [mul_sum,mul_assoc,sum_mul]
      apply sum_le_sum
      intro e he
      obtain ⟨u,⟨lo,gt⟩,_⟩ := denseMem.mp he
      unfold denseStart at lo
      have l : lower e < 512 := by omega
      apply le_trans _ (mul_le_mul_of_nonneg_left (row ok e u l) (Nat.cast_nonneg _))
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro i hi
      exact ih (denseJump e) (b+1) (.add ok (mem_sdiff.mp hi).1 u) (by omega)
        B sub size (by omega)
    unfold Clear at clean
    push Not at clean
    obtain ⟨i,mi,hit⟩ := clean
    have card := card_erase_add_one mi
    have price : D.fee (B.erase i).card (b+4) p ≤ D.fee B.card b p := by
      rw [←card] at done ⊢
      exact D.skip _ b p (by omega) hb hp done
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr price) pos)
    refine le_trans ?_ (ih (b+4) p ok (by omega) (B.erase i) ((erase_subset _ _).trans sub)
      (by omega) (by omega))
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i prev
      have q : omitPending v F (B.erase i) k t r S L (b+4) p a := by
        refine ⟨prev.1,?_⟩
        intro z hz sz good
        apply prev.2 z (by omega) sz
        intro j hj
        by_cases eq : j=i
        · subst j; exact apart i (sub mi) b z hb sz hz hit
        exact good j (mem_erase.mpr ⟨eq,hj⟩)
      rw [if_pos q]
    exact ite_nonneg (nn a) le_rfl

#print axioms omitContinue
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
