import Uniform2754CarrierFastFlow

/-! A single word can advance by at most seven marks. Sum over
the eight possible predecessors and ignore empty source cells. -/
namespace Uniform2754.CarrierRawMenu
open Finset CarrierDerivative

def atIndex (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | a+1 => f (a+1)

theorem atIndex_eq (f : ℕ → ℕ) : atIndex f = f := by
  funext i
  cases i <;> rfl

def window (n B : ℕ) (u : ℕ → ℕ) (f : Slot) (b : ℕ) :=
  total (fun d =>
    let a := b-7+d
    if a ≤ b ∧ a < n then
      if atIndex u a = 0 then 0 else atIndex u a * edge B a b (f a)
    else 0) 8

theorem window_eq (n B : ℕ) (u : ℕ → ℕ) (f : Slot) :
    window n B u f = step n B u f := by
  funext b
  let F (a : ℕ) := if a ≤ b ∧ a < n then u a * edge B a b (f a) else 0
  have lo : ∑ a ∈ range (b-7), F a = 0 := by
    refine sum_eq_zero fun a ha => ?_
    have := mem_range.mp ha
    simp [F,edge_off B a b (f a) (by omega)]
  have h : ∑ d ∈ range 8, F (b-7+d) = ∑ a ∈ range (b-7+8), F a := by
    rw [sum_range_add,lo,zero_add]
  rw [window,total_eq,step]
  calc
    _ = ∑ d ∈ range 8, F (b-7+d) := by
      refine sum_congr rfl fun d _ => ?_
      simp only [F,atIndex_eq]
      by_cases hz : u (b-7+d) = 0 <;> simp [hz]
    _ = ∑ a ∈ range (b-7+8), F a := h
    _ = ∑ a ∈ range (b-7+8+n), F a := by
      have zero : ∑ a ∈ range n, F (b-7+8+a) = 0 :=
        sum_eq_zero fun a _ => if_neg (by omega)
      rw [sum_range_add F (b-7+8) n,zero,add_zero]
    _ = _ := by
      rw [Nat.add_comm (b-7+8) n,sum_range_add]
      have zero : ∑ a ∈ range (b-7+8), F (n+a) = 0 :=
        sum_eq_zero fun a _ => if_neg (by omega)
      rw [zero,add_zero]
      refine sum_congr rfl fun a ha => ?_
      have := mem_range.mp ha
      rw [← edge_eq]
      unfold F
      split
      · rfl
      · rw [edge_off _ _ _ _ (by omega),mul_zero]

#print axioms window_eq
end Uniform2754.CarrierRawMenu
