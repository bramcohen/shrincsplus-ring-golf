import Uniform2754OutsideTripleDepleteTable
import Uniform2754OutsideTripleDepleteChain
import Uniform2754OutsideTripleHeterogeneous
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 25000

theorem densePay (b p : ℕ) (hb : b < 40) (hp : p ≤ b)
    (progress : denseFee b p ≠ scale) :
    (∑ e ∈ denseCandidates b p,(denseFee (denseJump e) (b+1):ℚ)) * (30/2048) ≤ denseFee b p := by
  have z := (denseTable ⟨b,hb⟩ ⟨p,by omega⟩).resolve_left progress
  change 30 * ((relevant b).map (denseDue b p)).sum ≤ 2048 * denseFee b p at z
  have h := (Nat.mul_le_mul_left 30 (sumList (relevant b) (denseDue b p))).trans z
  unfold denseDue eligible at h
  rw [←sum_filter] at h
  rw [←mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℚ)<2048),mul_comm _ 30,mul_comm _ 2048]
  unfold denseCandidates
  unfold relevant at h
  exact_mod_cast h

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- Only rows of markers in the left half are required. -/
structure DenseBudget (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) where
  C : History n → ℚ
  base : ∀ {S L}, Available S L → mass W (realizes k t r L) ≤ C L
  row : ∀ {S L}, Available S L → ∀ e ∈ tokens, lower e < 512 →
    (∑ i ∈ S,C ((e,i)::L)) ≤ 30/2048 * C L

theorem denseContinue (nn : ∀ a, 0 ≤ W a) (P : DenseBudget k t r W)
    (b p : ℕ) {S : Finset (Fin n)} {L : History n} (ok : Available S L) (hp : p ≤ b) :
    (scale:ℚ) * mass W (densePending k t r S L b p) ≤ (denseFee b p:ℚ) * P.C L := by
  suffices ∀ m, 40 ≤ b+m → (scale:ℚ) * mass W (densePending k t r S L b p) ≤
      (denseFee b p:ℚ) * P.C L from this 40 (by omega)
  have close (S : Finset (Fin n)) (L : History n) (ok : Available S L) (b p : ℕ)
      (done : denseFee b p = scale) :
      (scale:ℚ) * mass W (densePending k t r S L b p) ≤ (denseFee b p:ℚ) * P.C L := by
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
    by_cases done : denseFee b p = scale
    · exact close S L ok b p done
    have hb : b < 40 := by
      by_contra e
      exact done (if_neg e)
    have pos : 0 ≤ P.C L := le_trans (sum_nonneg
      (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base ok)
    apply le_trans (mul_le_mul_of_nonneg_left (denseExpand nn S L b p hb) (Nat.cast_nonneg _))
    apply le_trans _ (mul_le_mul_of_nonneg_right (densePay b p hb hp done) pos)
    rw [mul_sum,mul_assoc,sum_mul]
    apply sum_le_sum
    intro e he
    obtain ⟨u,⟨lo,gt⟩,_⟩ := denseMem.mp he
    unfold denseStart at lo
    have l : lower e < 512 := by omega
    apply le_trans _ (mul_le_mul_of_nonneg_left (P.row ok e u l) (Nat.cast_nonneg _))
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    exact ih (denseJump e) (b+1) (.add ok hi u) (by omega) (by omega)

theorem denseConditional (nn : ∀ a, 0 ≤ W a) (P : DenseBudget k t r W)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 1/64 * P.C [] := by
  have x := denseContinue nn P 0 0 .start le_rfl
  have pos : 0 ≤ P.C [] := le_trans (sum_nonneg
    (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base .start)
  have z : (denseFee 0 0:ℚ) ≤ (scale:ℚ)*(1/64) := by decide +kernel
  apply le_of_mul_le_mul_left _ (by unfold scale; positivity : (0:ℚ)<scale)
  rw [←mul_assoc]
  refine le_trans ?_ (x.trans (mul_le_mul_of_nonneg_right z pos))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    have v : DenseNeeds k t r a univ 0 0 := by
      intro z _ u
      obtain ⟨e,mem,hit,i,a⟩ := denseCover h ht hn u
      exact ⟨e,mem,hit,Or.inl rfl,i,mem_univ _,a⟩
    have hx : densePending k t r univ [] 0 0 a := ⟨by simp [realizes],v⟩
    rw [if_pos hx]
  exact ite_nonneg (nn a) le_rfl

theorem denseNear (nn : ∀ a, 0 ≤ W a)
    (rate : ∀ e ∈ tokens, lower e < 512 → affordable k t r W e)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 1/64 * ∑ a,W a := by
  let P : DenseBudget k t r W :=
    { C := fun L => mass W (realizes k t r L)
      base := fun _ => le_rfl
      row := fun ok e he lo => poolRow nn ok (rate e he lo) }
  have init : P.C [] = ∑ a,W a := by simp [P,mass,realizes]
  rw [←init]
  exact denseConditional nn P ht hn

#print axioms denseNear
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
