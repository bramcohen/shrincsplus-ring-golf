import Uniform2754ChainWarmProofTraceLagHornerPool

namespace WarmCore.Intake.Light.Lag.Horner.Choice.Pool
open Finset Polynomial WarmCore.Token
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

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

def count (g c G C r n : ℕ) := route g c G C r n (fun _ _ _ _ => 1)

theorem cap (g c G C r n : ℕ) (B : ℕ[X]) :
    Below ((count g c G C r n:ℕ[X])*B^n)
      (choices G (4*B) fun _ => choices (g-G) (2*B) fun _ =>
        choices C (4*B) fun _ => choices (c-C) (2*B) fun _ => choices r B (fun _ => 1)) := by
  simp only [count,route,acc,combEq,choices,Nat.cast_sum,Finset.sum_mul,Finset.mul_sum]
  apply sum
  intro u hu
  apply sum
  intro v hv
  split
  · simp only [Nat.cast_sum,sum_mul]
    apply sum
    intro z hz
    apply sum
    intro w hw
    split
    · next he =>
      let i := n-(u+v+(z+w))
      have hn : n=u+v+(z+w)+i := by unfold i;omega
      apply trans _ (single i r he.2 _)
      refine ⟨0,?_⟩
      simp only [add_zero,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
      rw [show B^n = B^(u+v+(z+w)+i) by exact congrArg (B^·) hn]
      unfold i
      ring
    · simp only [Nat.cast_zero,zero_mul]
      exact zeroBelow _
  · simp only [Nat.cast_zero,zero_mul]
    exact zeroBelow _

theorem cover_bound {N g c G C r : ℕ} (n : ℕ)
    (hG : G ≤ g) (hC : C ≤ c) (h : G+C ≤ 2) (hr : g+c+r ≤ N) :
    count g c G C r n ≤ (cover N 2 (X:ℕ[X])).coeff n := by
  have a := cap g c G C r n X
  simp only [sum_const,mul_one] at a
  have b := saturate (G+C) ((g-G)+(c-C)) r N 2 (X:ℕ[X]) h (by omega)
  rw [pow_add,pow_add] at b
  have z : ((count g c G C r n:ℕ[X])*X^n).coeff n ≤ (cover N 2 (X:ℕ[X])).coeff n := by
    apply Choice.coeff
    apply trans a
    convert b using 1
    ring
  simpa [coeff_natCast_mul] using z

#print axioms cover_bound
