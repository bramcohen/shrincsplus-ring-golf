import Uniform2754SmallCohort
namespace Uniform2754.ChainCompact.Full.Fiscal
open Finset Uniform2754.Small Uniform2754.Small.Packed _root_.Alias29.Radix
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
set_option exponentiation.threshold 220000

def price (p d n w : ℕ) (f : ℕ → ℕ) :=
  limb R0 ((1+4*R0)^w*((d+p*R0)^(n-w)*word n f)) n * d^w

def ok (p d n w : ℕ) (f : ℕ → ℕ) :=
  decide (w ≤ n ∧ 0 < d ∧ 5^w*((p+d)^(n-w)*M0) < R0) &&
  (List.range (n+1)).all (fun i => decide (f i ≤ M0))

theorem valid (n : ℕ) (f : ℕ → ℕ) (h : ∀ i ≤ n, f i ≤ M0) :
    Packed.Valid R0 n 0 M0 1 (word n f) (fun i => (f i:ℚ)) := by
  have read (i : ℕ) (hi : i ≤ n) : unpack R0 (word n f) i = f (n-i) := by
    rw [word,totalNeq]
    exact extract R0 (by decide) (n+1) (fun j => f (n-j))
      (fun j _ => (h _ (Nat.sub_le _ _)).trans_lt (by decide : M0 < R0)) i (by omega)
  constructor
  · intro i hi
    rw [read i hi]
    exact h _ (Nat.sub_le _ _)
  intro i _ hi
  rw [read i hi,Nat.cast_one,one_mul]

theorem price_eq (p d n w : ℕ) (f : ℕ → ℕ) (ho : ok p d n w f = true) :
    price p d n w f = Selection.pick p d 4 n n w f := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Nat.lt_succ_iff] at ho
  obtain ⟨⟨hw,hd,hfit⟩,hf⟩ := ho
  have v := valid n f hf
  have h := iter (iter v p d (n-w) hd
    (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) hfit)) 4 1 w (by decide) hfit
  have cert := h.exactAt n (by omega) le_rfl
  simp only [Nat.sub_self,Nat.cast_ofNat,Nat.cast_one,div_one,one_pow,one_mul,mul_one,field] at cert
  have z := Selection.pick_eq p d 4 n n w 1 f hd le_rfl (by decide)
  simp only [Nat.cast_one,Nat.cast_ofNat,div_one,mul_one,selected_eq] at z
  apply Nat.cast_injective (R:=ℚ)
  unfold price limb
  rw [Nat.cast_mul,cert,z]
  push_cast
  rw [show (d:ℚ)^n = (d:ℚ)^(n-w)*d^w by rw [←pow_add,Nat.sub_add_cancel hw]]
  ring

theorem scale (p d n w c : ℕ) (f : ℕ → ℕ) :
    Selection.pick p d 4 n n w (fun i => c*f i) = c*Selection.pick p d 4 n n w f := by
  simp only [Selection.pick,Clip.sum_eq,mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

def payment (p d n w c : ℕ) (f : ℕ → ℕ) :=
  c * (if ok p d n w f then price p d n w f else Selection.pick p d 4 n n w f)

theorem payment_eq (p d n w c : ℕ) (f : ℕ → ℕ) :
    payment p d n w c f = Selection.pick p d 4 n n w (fun i => c*f i) := by
  rw [scale,payment]
  split
  · rw [price_eq _ _ _ _ _ (by assumption)]
  rfl

#print axioms payment_eq
end Uniform2754.ChainCompact.Full.Fiscal
