import Uniform2754HighSourceRollingPulse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open Uniform2754.HighSource
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open Signed
theorem homogeneous (f : ℕ → ℚ) (r : ℚ) (k i : ℕ) :
    mix (List.replicate k (1,r)) f i =
      ∑ j ∈ range (k+1), (k.choose j:ℚ)*r^j*f (i+j) := by
  induction k generalizing i with
  | zero => simp [mix]
  | succ k ih =>
    rw [List.replicate_succ,mix,one_mul,ih,ih,mul_sum,
      sum_range_succ' (fun j => ((k+1).choose j:ℚ)*r^j*f (i+j)),

      sum_range_succ' (fun j => (k.choose j:ℚ)*r^j*f (i+j))]
    simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one,one_mul,Nat.add_zero,
      Nat.choose_succ_succ,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    rw [sum_range_succ (fun j => (k.choose (j+1):ℚ)*r^(j+1)*f (i+(j+1)))]
    simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k),Nat.cast_zero,zero_mul,add_zero]
    have t (j : ℕ) : r * ((k.choose j:ℚ)*r^j*f (i+1+j)) =
        (k.choose j:ℚ)*r^(j+1)*f (i+(j+1)) := by
      rw [show i+1+j=i+(j+1) by omega,pow_succ]
      ring
    simp_rw [t]
    ring

theorem invoice (T : Rolling.Table) (c k n : ℕ) (r s : ℚ) :
    Rolling.ordered T c (List.replicate k (1,r) ++ List.replicate n (1,s)) =
    ∑ i ∈ range (k+1), (k.choose i:ℚ)*r^i *
      ∑ j ∈ range (n+1), (n.choose j:ℚ)*s^j *
        ((i+j).factorial * T (Rolling.terminal c (i+j))) := by
  rw [Rolling.ordered,←nest,homogeneous]
  simp only [Nat.zero_add,homogeneous]

#print axioms invoice
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
