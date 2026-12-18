import Uniform2754ChainWarmProofTraceLagHornerEnvelope
namespace WarmCore.Intake.Light.Lag.Horner
open Finset
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

theorem rise_le {N : ℕ → ℕ} {m bound : ℕ}
    (h : ∀ l ≤ m,N 0 < N l → N l < N 0+(2^l-1)*bound) :
    rise N m ≤ bound := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [rise]
    refine max_le (ih fun l hl => h l (by omega)) ?_
    rw [riseAt]
    split
    · exact Nat.zero_le _
    next hn =>
      have hr := h (m+1) le_rfl (by omega)
      have hp : 0 < 2^(m+1)-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))
      apply Nat.succ_le_of_lt
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      rw [mul_comm]
      omega

theorem strictRise {N : ℕ → ℕ} {l m : ℕ} (hl : l ≤ m) (hs : N 0 < N l) :
    N l < N 0 + (2^l-1)*rise N m := by
  have hk : l ≠ 0 := by intro he; subst l;omega
  have hp : 0 < 2^l-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hk)
  have h := capRise N m l hl
  rw [riseAt,if_neg (by omega : ¬ N l ≤ N 0)] at h
  have hd := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_of_succ_le h)
  rw [mul_comm] at hd
  omega

theorem riseAdd (N M : ℕ → ℕ) (m : ℕ) :
    rise (fun l => N l + M l) m ≤ rise N m + rise M m := by
  apply rise_le
  intro l hl hs
  rw [mul_add,add_add_add_comm]
  by_cases h : N 0 < N l
  · exact Nat.add_lt_add_of_lt_of_le (strictRise hl h)
      (le_trans (point M l) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (capRise M m l hl)) _))
  · exact Nat.add_lt_add_of_le_of_lt (by omega) (strictRise (N:=M) hl (by omega))

theorem riseScale (N : ℕ → ℕ) (m w : ℕ) :
    rise (fun l => w*N l) m ≤ w*rise N m := by
  apply rise_le
  intro l hl hs
  have h := strictRise (N:=N) hl (Nat.lt_of_mul_lt_mul_left hs)
  have hw : 0 < w := by by_contra! hz;rw [show w=0 by omega] at hs;simp at hs
  rw [mul_left_comm,←mul_add]
  exact Nat.mul_lt_mul_of_pos_left h hw

theorem riseWeighted {α : Type} (S : Finset α) (w : α → ℕ) (N : α → ℕ → ℕ) (m : ℕ) :
    rise (fun j => ∑ c ∈ S,w c*N c j) m ≤ ∑ c ∈ S,w c*rise (N c) m := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    apply rise_le
    intros
    omega
  | @insert c S hc ih =>
    simp only [sum_insert hc]
    exact le_trans (riseAdd (fun l => w c*N c l) (fun l => ∑ t ∈ S,w t*N t l) m)
      (Nat.add_le_add (riseScale _ _ _) ih)

theorem anchorWeighted {α : Type} (S : Finset α) (w : α → ℕ) (N : α → ℕ → ℕ) (m : ℕ) :
    anchor (fun j => ∑ c ∈ S,w c*N c j) m ≤ ∑ c ∈ S,w c*anchor (N c) m := by
  apply max_le
  · exact sum_le_sum fun c _ => Nat.mul_le_mul_left _ (le_max_left _ _)
  exact le_trans (riseWeighted S w N m)
    (sum_le_sum fun c _ => Nat.mul_le_mul_left _ (le_max_right _ _))

#print axioms anchorWeighted
