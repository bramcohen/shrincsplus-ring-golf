import Uniform2754ChainLateProofPeel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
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

#print axioms peelPresent
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
