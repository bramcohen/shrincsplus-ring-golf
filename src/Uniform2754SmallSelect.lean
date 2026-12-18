import Uniform2754SmallChord
namespace Uniform2754.Small
open Finset
noncomputable section
set_option maxHeartbeats 1600000

def coeff (r : ℚ) (n j : ℕ) := (n.choose j : ℚ) * r^j

theorem expand (r : ℚ) (n : ℕ) (f : ℕ → ℚ) (i : ℕ) :
    many r n f i = ∑ j ∈ range (n+1), coeff r n j * f (i+j) := by
  induction n generalizing i with
  | zero => simp [many,coeff]
  | succ n ih =>
    rw [many_succ,addOwner,ih,ih,mul_sum,sum_range_succ' _ (n+1)]
    conv_lhs => lhs; rw [sum_range_succ' _ n]
    conv_rhs => lhs; rw [sum_range_succ _ n]
    conv_lhs => rhs; rw [sum_range_succ _ n]
    simp only [coeff, Nat.choose_succ_succ,Nat.choose_succ_self, Nat.choose_self,
      Nat.choose_zero_right,Nat.cast_add,Nat.cast_one,pow_zero,pow_succ,
      Nat.add_zero,zero_add,one_mul, Nat.add_assoc, Nat.add_comm 1]
    have eq : ∀ j, (↑(n.choose j) + ↑(n.choose j.succ) : ℚ) * (r^j*r) * f (i+(j+1)) =
        ↑(n.choose (j+1)) * (r^j*r) * f (i+(j+1)) +
        r * (↑(n.choose j) * r^j * f (i+(j+1))) := by intro j; ring
    simp only [eq,sum_add_distrib]
    ring

def selected (a b : ℚ) (n w : ℕ) (f : ℕ → ℚ) :=
  ∑ i ∈ range (w+1), ∑ j ∈ range (n-w+1), coeff b w i * coeff a (n-w) j * f (i+j)

theorem selected_eq (a b : ℚ) (n w : ℕ) (f : ℕ → ℚ) :
    selected a b n w f = many b w (many a (n-w) f) 0 := by
  simp only [selected, expand, zero_add, mul_sum, mul_assoc]

theorem selected_convex {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ)
    {f : ℕ → ℚ} (hf : ∀ i, 0 ≤ f i) :
    ConvexRow (fun w => selected a b n w f) n := by
  simp only [selected_eq]
  exact selection_convex ha hb n hf

theorem overflow_convex {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {n m h : ℕ} (fit : h+m ≤ n) {f : ℕ → ℚ} (hf : ∀ i, 0 ≤ f i) :
    ConvexRow (fun w => selected a b n (h+w) f) m := by
  intro i hi
  simpa only [Nat.add_assoc] using selected_convex ha hb n hf (h+i) (by omega)

#print axioms overflow_convex
end
end Uniform2754.Small
