import Uniform2754ChainLateProofSeparable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Paired Reentry.Paired.Forest Paths Single
open _root_.Alias29.CDF
variable {B D : Type} [Fintype B] [DecidableEq B]

theorem peelFactor (w f : B → ℚ) (P : (B → ℕ) → ℚ) (n : ℕ) :
    convolution w (fun h => P h * ∏ b, f b ^ h b) n 0 =
      convolution (fun b => w b * f b) P n 0 := by
  rw [← allLabelsSum,← allLabelsSum]
  simp only [Pi.zero_apply,zero_add]
  apply sum_congr rfl
  intro g _
  rw [← typeProduct g f,prod_mul_distrib]
  ring

theorem peelExpansion (w : B → ℚ) (S : Finset D) (c : D → ℚ)
    (F : D → B → ℚ) (P : (B → ℕ) → ℚ) (n : ℕ) :
    convolution w (fun h => P h * expansion S c F h) n 0 =
      ∑ d ∈ S, c d * convolution (fun b => w b * F d b) P n 0 := by
  simp_rw [← peelFactor]
  simp only [← allLabelsSum,Pi.zero_apply,zero_add,expansion,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro g _
  ring

theorem peelMean [Fintype D] (w : B → ℚ) (P : (B → ℕ) → ℚ)
    (F : D → (B → ℕ) → ℚ) (n : ℕ) :
    convolution w (fun h => P h * avg (fun d => F d h)) n 0 =
      avg (fun d => convolution w (fun h => P h * F d h) n 0) := by
  simp only [← allLabelsSum,Pi.zero_apply,zero_add,avg]
  simp_rw [← mul_div_assoc,div_mul_eq_mul_div,mul_sum,sum_mul]
  rw [←sum_div,sum_comm]

theorem peelSlot (w : B → ℚ) (P : (B → ℕ) → ℚ) (n j : ℕ)
    (q : Fin 11 → B → Choice) (b : Fin 11) (d : Mask) (hb : 4*b.val ≤ j) :
    convolution w (fun h => P h * slotByType j h q b d) n 0 =
      avg (fun a : Fin (Paths.radix b.val) => ∑ z : Masks.Mask,
        orientation (fixedMask (j-4*b.val) d) z *
          convolution (fun v => w v * stripAt b (j-4*b.val) (q b v) a z) P n 0) := by
  let F := fun (a : Fin (Paths.radix b.val)) (z : Masks.Mask) (v : B) =>
    stripAt b (j-4*b.val) (q b v) a z
  let c := orientation (fixedMask (j-4*b.val) d)
  have e (h) : slotByType j h q b d = avg (fun a => expansion univ c (F a) h) := by
    rw [slotByType,if_pos hb]
    rfl
  simp_rw [e]
  rw [peelMean w P (fun a => expansion univ c (F a))]
  apply congrArg avg
  funext a
  exact peelExpansion w univ c (F a) P n
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

set_option maxRecDepth 12000
variable {B : Type} [Fintype B] [DecidableEq B]

def forbid (f : B → Bool) (b : B) : ℚ := if f b then 0 else 1

theorem absent (f : B → Bool) (h : B → ℕ) :
    (∏ b, forbid f b ^ h b) = if signalTally h f = 0 then 1 else 0 := by
  unfold signalTally
  split
  · rename_i e
    apply prod_eq_one
    intro b _
    have small : (if f b then h b else 0) ≤ ∑ v, if f v then h v else 0 :=
      single_le_sum (f:=fun v => if f v then h v else 0) (fun _ _ => Nat.zero_le _) (mem_univ b)
    rw [e] at small
    by_cases a : f b = true
    · rw [if_pos a] at small
      rw [show h b = 0 by omega,pow_zero]
    · simp [forbid,a]
  · rename_i e
    have m : ∃ b, f b = true ∧ h b ≠ 0 := by
      by_contra! bad
      exact e (sum_eq_zero fun b _ => by split;rename_i hb; exact bad b hb;rfl)
    obtain ⟨b,hb,ne⟩ := m
    apply prod_eq_zero (mem_univ b)
    rw [forbid,if_pos hb,zero_pow ne]

theorem peelAbsent (w : B → ℚ) (f : B → Bool) (P : (B → ℕ) → ℚ) (n : ℕ) :
    convolution w (fun h => if signalTally h f = 0 then P h else 0) n 0 =
      convolution (fun b => w b * forbid f b) P n 0 := by
  rw [← peelFactor]
  have eq (h : B → ℕ) : P h * ∏ b, forbid f b ^ h b =
      if signalTally h f = 0 then P h else 0 := by
    rw [absent]
    split <;> simp
  simp_rw [eq]

theorem peelPresent (w : B → ℚ) (f : B → Bool) (P : (B → ℕ) → ℚ) (n : ℕ) :
    convolution w (fun h => if 0 < signalTally h f then P h else 0) n 0 =
      convolution w P n 0 - convolution (fun b => w b * forbid f b) P n 0 := by
  rw [← peelAbsent]
  simp only [← allLabelsSum,← sum_sub_distrib,Pi.zero_apply,zero_add]
  apply sum_congr rfl
  intro g _
  by_cases e : signalTally (freq g) f = 0
  · simp [e]
  · simp [e,Nat.pos_of_ne_zero e]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
