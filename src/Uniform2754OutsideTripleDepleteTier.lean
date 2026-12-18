import Uniform2754OutsideTripleDepleteReserve
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 20000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- Retain support restrictions for the near branch when accounting for
a depleted marker supply. Only left-half markers need a budget. -/
structure LeftDepletion (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (Q : ℕ) where
  C : History n → ℚ
  base : ∀ {S L}, Available S L → mass W (realizes k t r L) ≤ C L
  row : ∀ {S L}, Available S L → ∀ e ∈ tokens, lower e < 512 →
    (∑ i ∈ S, C ((e,i)::L)) ≤ ((Q-L.length:ℕ):ℚ)/2048 * C L

def LeftDepletion.budget {Q : ℕ} (P : LeftDepletion k t r W Q) (nn : ∀ a, 0 ≤ W a) :
    DenseBudget k t r W where
  C L := reserve (Q-L.length) * P.C L
  base := by
    intro S L ok
    have pos : 0 ≤ P.C L := le_trans (sum_nonneg
      (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base ok)
    exact (P.base ok).trans (le_mul_of_one_le_left pos (reserve_ge _))
  row := by
    intro S L ok e he lo
    have pos : 0 ≤ P.C L := le_trans (sum_nonneg
      (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base ok)
    simp only [List.length_cons,←mul_sum,←Nat.sub_sub]
    apply le_trans (mul_le_mul_of_nonneg_left (P.row ok e he lo) (zero_le_one.trans (reserve_ge _)))
    rw [mul_left_comm,←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (reserve_step (Q-L.length)) pos

theorem depletedNear {Q : ℕ} {q : ℚ} (nn : ∀ a,0 ≤ W a)
    (P : LeftDepletion k t r W Q)
    (cheap : (∑ i : Fin n,mass W (realizes k t r [((0,0),i)])) ≤ (q/2048)*P.C [])
    (room : (7/4)*reserve Q + q ≤ 32)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 1/64 * P.C [] := by
  have pos : 0 ≤ P.C [] := le_trans (sum_nonneg
    (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base .start)
  apply (rootSplit nn (P.budget nn) ht hn).trans
  refine le_trans (add_le_add (le_refl _) cheap) ?_
  change 7/8192*(reserve Q * P.C []) + q/2048*P.C [] ≤ _
  rw [←mul_assoc,←add_mul]
  apply mul_le_mul_of_nonneg_right _ pos
  linarith only [room]

theorem tierRoom :
    ((7/4)*reserve 32 + 30 ≤ 32) ∧
    ((7/4)*reserve 34 + 59/2 ≤ 32) ∧
    ((7/4)*reserve 36 + 143/5 ≤ 32) ∧
    ((7/4)*reserve 37 + 55/2 ≤ 32) := by decide +kernel

#print axioms depletedNear
#print axioms tierRoom
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
