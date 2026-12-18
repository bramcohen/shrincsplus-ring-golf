import Uniform2754ChainWarmProofTraceLagHornerSlice
import Uniform2754ChainWarmProofTraceLagPower
namespace WarmCore.Intake.Light.Lag.Horner.Choice
open Finset Polynomial WarmCore.Token
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

private theorem acc (f : ℕ → ℕ) (n : ℕ) : accumulate f n = ∑ i ∈ range n,f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accumulate,ih,sum_range_succ]

private theorem combEq (n k : ℕ) : comb n k = n.choose k := by
  induction k with
  | zero => simp [comb]
  | succ k h =>
    rw [comb,h,← Nat.choose_succ_right_eq,Nat.mul_div_cancel]
    omega

theorem isolate (g c G C r t b : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :
    route g c G C r (t+b) (fun k u a z => if k=t then f k u a z else 0) =
      (∑ u ∈ range (G+1),if u≤t ∧ t-u≤g-G then
        (G.choose u * 4^u)*((g-G).choose (t-u)*2^(t-u)) *
          filtered C (c-C) r b (fun z w _ => f t u (z+w) z)
        else 0) := by
  simp only [route,acc,combEq,filtered,choices,Nat.cast_id]
  apply sum_congr rfl
  intro u hu
  have off : ∀ v, u+v ≠ t → ∀ z w, (if u+v=t then f (u+v) u (z+w) z else 0) = 0 := by
    intro v hn z w
    rw [if_neg hn]
  by_cases ok : u≤t ∧ t-u≤g-G
  · rw [if_pos ok,sum_eq_single_of_mem (t-u) (mem_range.mpr (by omega))]
    · rw [show u+(t-u)=t by omega,if_pos (by omega : t≤t+b)]
      simp only [if_true,Nat.add_le_add_iff_left,Nat.add_sub_add_left,Finset.mul_sum]
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro w _
      split <;> ring
    intro v _ ne
    simp [off v (by omega)]
  · rw [if_neg ok]
    apply sum_eq_zero
    intro v hv
    have := mem_range.mp hv
    simp [off v (by omega)]

#print axioms isolate
