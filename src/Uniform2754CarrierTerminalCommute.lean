import Uniform2754CarrierTerminalPair

/-! Commute multiplication by the end-count series past a transition.
The middle table only needs to be evaluated once at mask size zero. -/
namespace Uniform2754.CarrierTerminal
open Finset CarrierDerivative
noncomputable section
set_option maxHeartbeats 2200000

theorem pad_triangle (h : ℕ) (F : ℕ → ℕ → ℕ) :
    (∑ j ∈ range (h+1), ∑ b ∈ range (h-j+1), F j b) =
    ∑ j ∈ range (h+1), ∑ b ∈ range (h+1), if j+b ≤ h then F j b else 0 := by
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [← sum_filter]
  congr 1
  ext b
  simp only [mem_filter,mem_range]
  omega

theorem flip_triangle (h : ℕ) (F : ℕ → ℕ → ℕ) :
    (∑ j ∈ range (h+1), ∑ b ∈ range (h-j+1), F j b) =
    ∑ b ∈ range (h+1), ∑ j ∈ range (h-b+1), F j b := by
  rw [pad_triangle,pad_triangle h (fun b j => F j b),sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => by rw [Nat.add_comm j b]

def extend (ρ : ℕ → ℕ) (T : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ :=
  fun i h => ∑ b ∈ range (h+1), ρ b * T i (h-b)

def series (ρ : ℕ → ℕ) (T : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0 => T
  | m+1 => extend ρ (series ρ T m)

def expanded (ρ : ℕ → ℕ) (T : ℕ → ℕ → ℕ) : Coeff :=
  fun i h m => series ρ T m i h

theorem base_succ (v : Invoice) (ρ : ℕ → ℕ) (m i h r : ℕ) :
    base v ρ (m+1) i h r = extend ρ (fun k l => base v ρ m k l r) i h := by
  simp only [base, initial, power, Nat.succ_add, convolution, total_eq, extend, mul_sum]
  rw [flip_triangle]
  refine sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
  rw [Nat.sub_sub,Nat.sub_sub,Nat.add_comm j b]
  ring

theorem base_zero (v : Invoice) (ρ : ℕ → ℕ) :
    base v ρ 0 = expanded ρ (seed v) := by
  funext i h m
  induction m generalizing h with
  | zero =>
    simp only [base,initial,total_eq,power,convolution,expanded,series]
    rw [sum_eq_single_of_mem h (mem_range.mpr (by omega))]
    · simp
    · intro b hb ne
      have := mem_range.mp hb
      simp [show h-b ≠ 0 by omega]
  | succ m ih =>
    rw [show base v ρ 0 i h (m+1) = base v ρ (m+1) i h 0 by simp [base],base_succ]
    simp only [expanded,series,extend]
    refine sum_congr rfl fun b _ => congrArg (ρ b * ·) ?_
    simpa only [base,Nat.add_zero,Nat.zero_add,expanded] using ih (h-b)

variable {α : Type*} [Fintype α] (size : α → ℕ) (R : Ranks α) (v : Invoice) (ρ : ℕ → ℕ)

theorem middle_succ (i h m : ℕ) :
    middle size R v ρ i h (m+1) = extend ρ (fun k l => middle size R v ρ k l m) i h := by
  simp only [middle,step,base_succ,extend,mul_sum]
  rw [flip_triangle h (fun b j => ∑ k ∈ range (i+j+1), ∑ a : α,
    ρ b * (R i j k a * base v ρ m k (h-b-j) (size a)))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (s := range (h-j+1))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [Nat.sub_sub,Nat.sub_sub,Nat.add_comm j b]
  ring

def applySeries (T : ℕ → ℕ → ℕ) (σ : ℕ → ℕ) := step size R (expanded σ T)

theorem middle_eq :
    middle size R v ρ = expanded ρ (applySeries size R (seed v) ρ) := by
  funext i h m
  induction m generalizing h with
  | zero => simp only [middle,base_zero,expanded,series,applySeries]
  | succ m ih =>
    rw [middle_succ]
    simp only [expanded,series,extend]
    exact sum_congr rfl fun b _ => congrArg (ρ b * ·) (ih (h-b))

theorem result_eq :
    result size R v ρ = applySeries size R (applySeries size R (seed v) ρ) ρ := by
  rw [result,middle_eq]
  rfl

#print axioms result_eq
end
end Uniform2754.CarrierTerminal
