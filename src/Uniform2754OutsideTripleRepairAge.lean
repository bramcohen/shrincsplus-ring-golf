import Uniform2754OutsideTripleRepairBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

/-- Retain the finite price of the initial excess until helper depletion
brings the row back to the verified probe rate. -/
def reserve : ℕ → ℚ
  | 0 => 1
  | q+1 => max 1 (((q:ℚ)+1)/30) * reserve q

theorem reserve_ge (q : ℕ) : 1 ≤ reserve q := by
  induction q with
  | zero => exact le_rfl
  | succ q ih =>
    rw [reserve]
    exact one_le_mul_of_one_le_of_one_le (le_max_left ..) ih

theorem reserve_step (q : ℕ) :
    (q:ℚ)/2048 * reserve (q-1) ≤ 30/2048 * reserve q := by
  cases q with
  | zero => norm_num [reserve]
  | succ q =>
    rw [Nat.succ_sub_one,reserve,Nat.cast_succ,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (reserve_ge _))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_max_right 1 (((q:ℚ)+1)/30))
      (by norm_num : (0:ℚ) ≤ 30/2048))
    ring

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- Q is the initial row allowance in units of 1/2048, including any age
premium. The branch conditions refer to the same physical continuation W. -/
structure Depleting (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (Q : ℕ) where
  C : History n → ℚ
  base : ∀ {S L}, Available S L → mass W (realizes k t r L) ≤ C L
  row : ∀ {S L}, Available S L → ∀ e ∈ tokens,
    (∑ i ∈ S, C ((e,i)::L)) ≤ ((Q-L.length:ℕ):ℚ)/2048 * C L

def Depleting.budget {Q : ℕ} (P : Depleting k t r W Q) (nn : ∀ a, 0 ≤ W a) :
    Budget k t r W where
  C L := reserve (Q-L.length) * P.C L
  base := by
    intro S L ok
    have pos : 0 ≤ P.C L := le_trans (sum_nonneg
      (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base ok)
    exact (P.base ok).trans (le_mul_of_one_le_left pos (reserve_ge _))
  row := by
    intro S L ok e he
    have pos : 0 ≤ P.C L := le_trans (sum_nonneg
      (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base ok)
    simp only [List.length_cons,←mul_sum,←Nat.sub_sub]
    apply le_trans (mul_le_mul_of_nonneg_left (P.row ok e he) (zero_le_one.trans (reserve_ge _)))
    rw [mul_left_comm,←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (reserve_step (Q-L.length)) pos

theorem depleting {Q : ℕ} (nn : ∀ a, 0 ≤ W a) (P : Depleting k t r W Q)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ (678/1000000)*reserve Q * P.C [] := by
  rw [mul_assoc]
  exact conditional nn (P.budget nn) ht hn

theorem rate34 (nn : ∀ a, 0 ≤ W a) (P : Depleting k t r W 34)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ (1/1000)*P.C [] := by
  have pos : 0 ≤ P.C [] := le_trans (sum_nonneg
    (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base .start)
  exact (depleting nn P ht hn).trans
    (mul_le_mul_of_nonneg_right (by decide +kernel) pos)

/-- Keep exceptional mass separately. No independence between the exceptional
background and any earlier repair, pinned helper or guard is required. -/
theorem exceptional {V E : Bucket n → ℚ} (hv : ∀ a, 0 ≤ V a) (he : ∀ a, 0 ≤ E a)
    (split : ∀ a, W a ≤ V a + E a) (P : Depleting k t r V 34)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ (1/1000)*P.C [] + ∑ a, E a := by
  refine le_trans ?_ (add_le_add (rate34 hv P ht hn) (le_refl _))
  unfold mass
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro a _
  split
  · exact split a
  simpa using he a

#print axioms depleting
#print axioms exceptional
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
