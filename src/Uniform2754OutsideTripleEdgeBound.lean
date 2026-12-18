import Uniform2754OutsideTripleEdgePay
import Uniform2754OutsideTripleRepairIID
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Finset Repair Contacts Batch Tensor
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 20000

def deplete : ℕ → ℚ
  | 0 => 1
  | i+1 => max 1 ((i+1:ℚ)/10 * deplete i)

theorem depOne (i : ℕ) : 1 ≤ deplete i := by cases i <;> simp [deplete]
theorem depStep (i : ℕ) : (i:ℚ)*deplete (i-1) ≤ 10 * deplete i := by
  cases i with
  | zero => norm_num [deplete]
  | succ i =>
    rw [Nat.succ_sub_one, Nat.cast_succ, deplete]
    linarith only [le_max_right (1:ℚ) ((i+1:ℚ)/10 * deplete i)]

variable {n : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ}

def need (k : Fin 3) (r : Ticket) (S : Finset (Fin n)) (L : Repair.History n) (b g : ℕ)
    (a : Bucket n) := realizes k 0 r L a ∧ Chain k r a S b g

private theorem gate {α : Type} (A : Finset α) (P : Prop) [Decidable P] (f : α → ℚ) :
    (if P then ∑ i ∈ A, f i else 0) = ∑ i ∈ A, if P then f i else 0 := by
  by_cases h : P <;> simp [h]

theorem expand (nn : ∀ a, 0 ≤ W a) (S : Finset (Fin n)) (L : Repair.History n) (b g : ℕ) :
    mass W (need k r S L b g) ≤
      (if 1024-b ≤ 31 ∧ 1024-b ≤ g then mass W (realizes k 0 r L) else 0) +
      ∑ e ∈ (menu b).toFinset, if skip b e ≤ 31 ∧ skip b e ≤ g ∧ b < nextPos e ∧ e ∈ tokens then
        ∑ i ∈ S, mass W (need k r (S.erase i) ((e,i)::L) (nextPos e) (g-skip b e)) else 0 := by
  unfold mass
  simp_rw [sum_comm (s:=S) (t:=univ),gate (univ : Finset (Bucket n))]
  rw [sum_comm (s:=(menu b).toFinset) (t:=univ),←sum_add_distrib]
  apply sum_le_sum
  intro a _
  split
  · rename_i hit
    cases hit.2 with
    | finish s c =>
      refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg (fun _ _ =>
        ite_nonneg (sum_nonneg (fun _ _ => ite_nonneg (nn a) le_rfl)) le_rfl)))
      rw [if_pos ⟨s,c⟩,if_pos hit.1]
    | @step _ _ _ e i he age gt short cost hi occ rest =>
      refine le_trans ?_ (le_add_of_nonneg_left (ite_nonneg (ite_nonneg (nn a) le_rfl) le_rfl))
      apply le_trans _ (single_le_sum (fun _ _ => ite_nonneg
        (sum_nonneg (fun _ _ => ite_nonneg (nn a) le_rfl)) le_rfl)
        (List.mem_toFinset.mpr (entered b e he age gt short)))
      rw [if_pos ⟨short,cost,gt,he⟩]
      apply le_trans _ (single_le_sum (fun _ _ => ite_nonneg (nn a) le_rfl) hi)
      refine le_of_eq (Eq.symm (if_pos ⟨?_,rest⟩))
      intro z hz
      rcases List.mem_cons.mp hz with rfl|u
      · exact occ
      exact hit.1 _ u
  exact add_nonneg (ite_nonneg (ite_nonneg (nn a) le_rfl) le_rfl) (sum_nonneg (fun _ _ =>
    ite_nonneg (sum_nonneg (fun _ _ => ite_nonneg (nn a) le_rfl)) le_rfl))

theorem continued (nn : ∀ a, 0 ≤ W a)
    (paid : ∀ {S L}, Available S L → mass W (realizes k 0 r L) ≤ rate^L.length * ∑ a,W a)
    (b g : ℕ) (hb : b ≤ 1024) {S : Finset (Fin n)} {L : Repair.History n} (ok : Available S L) :
    (base:ℚ) * mass W (need k r S L b g) ≤
      value b * (ratio^g * deplete S.card * rate^L.length * ∑ a,W a) := by
  suffices ∀ m : ℕ, 1024 ≤ b+m → (base:ℚ) * mass W (need k r S L b g) ≤
      value b * (ratio^g * deplete S.card * rate^L.length * ∑ a,W a) from this 1024 (by omega)
  have rp : 0 ≤ rate := by norm_num [rate]
  have one : 1 ≤ ratio := by norm_num [ratio]
  have ratioNN : 0 ≤ ratio := zero_le_one.trans one
  have ws : 0 ≤ ∑ a,W a := sum_nonneg fun _ _ => nn _
  intro m
  induction m using Nat.strong_induction_on generalizing b g S L with
  | h m ih =>
    intro mlo
    have pos : 0 ≤ deplete S.card := zero_le_one.trans (depOne _)
    have marked := paid ok
    by_cases done : b = 1024
    · subst b
      rw [show value 1024 = base by rfl]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine le_trans ?_ (marked.trans ?_)
      · unfold mass; apply sum_le_sum; intro a _
        split
        · rename_i h; rw [if_pos h.1]
        exact ite_nonneg (nn _) le_rfl
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (pow_nonneg rp _)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one) (depOne _))) ws
    apply le_trans (mul_le_mul_of_nonneg_left (expand (k:=k) (r:=r) nn S L b g) (Nat.cast_nonneg _))
    apply le_trans _ (mul_le_mul_of_nonneg_right (pay b (by omega)) (by positivity))
    rw [mul_add,add_mul]
    apply add_le_add
    · split
      · rename_i ok'
        rw [mul_assoc (base:ℚ)]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply marked.trans
        rw [←mul_assoc,←mul_assoc,←mul_assoc,mul_comm (price _) _,compensate _ _ ok'.1 ok'.2]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (pow_nonneg rp _)
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one) (depOne _))) ws
      rw [mul_zero]
      unfold price
      positivity
    rw [mul_sum,sum_mul,sum_mul]
    apply sum_le_sum
    intro e he
    split
    · rename_i ex
      obtain ⟨d,c,gt,u⟩ := ex
      rw [mul_sum]
      refine le_trans (sum_le_sum (fun i hi => ih (1024-nextPos e) (by omega)
        (nextPos e) (g-skip b e) (min_le_left _ _) (.add ok hi u) (by omega))) ?_
      have hcard (i) (hi : i ∈ S) : (S.erase i).card = S.card-1 := card_erase_of_mem hi
      simp only [List.length_cons,pow_succ]
      rw [sum_congr rfl (fun i hi => by rw [hcard i hi] : ∀ i ∈ S, (value (nextPos e):ℚ) * (ratio^(g-skip b e) * deplete (S.erase i).card * (rate^L.length*rate) * ∑ a,W a) = (value (nextPos e):ℚ) *
         (ratio^(g-skip b e) * deplete (S.card-1) * (rate^L.length*rate) * ∑ a,W a)),
         sum_const,nsmul_eq_mul,←compensate _ _ d c]
      have px : 0 ≤ price (skip b e) := by unfold price; positivity
      have w := mul_le_mul_of_nonneg_right (depStep S.card)
          (show 0 ≤ (value (nextPos e):ℚ)*ratio^g*price (skip b e)*rate^L.length*rate*(∑ a,W a)
            by positivity)
      linarith only [w]
    rw [mul_zero]
    unfold price
    positivity

#print axioms continued
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
