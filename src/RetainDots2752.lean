import RetainProductsProof2752
import Uniform2754LightSleepyPascal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset SleepyPascal
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open RetainPacked2752.Products
namespace WalkDots
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem cold (f : ℕ → ℕ) (n k x : ℕ) (hk : k ≤ n) :
    sleepy f (n+1) k x = 2048*sleepy f n k x + sleepy f n k (x+1) := by
  induction k generalizing n x with
  | zero => simp [sleepy]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h : k ≤ n := by omega
      have hot (m y : ℕ) : sleepy f (m+1) (k+1) y =
          2048*sleepy f m k y + 8*sleepy f m k (y+1) := by simp [sleepy]
      rw [hot, hot n x, hot n (x+1), ih n x h, ih n (x+1) h]
      ring

theorem warm (f : ℕ → ℕ) (L z x : ℕ) (hz : z ≤ L) :
    sleepy f L z x = ∑ j ∈ range (z+1),
      z.choose j * 1^(z-j) * 7^j * sleepy f (L-j) 0 (x+j) := by
  induction z generalizing L x with
  | zero => simp
  | succ z ih =>
    cases L with
    | zero => omega
    | succ L =>
      have h : z ≤ L := by omega
      have step := pascal_step (fun j => sleepy f (L+1-j) 0 (x+j)) 1 7 z
      rw [step, ← ih (L+1) x (by omega)]
      have eq : (∑ j ∈ range (z+1),
          z.choose j * 1^(z-j) * 7^j * sleepy f (L+1-(j+1)) 0 (x+(j+1))) =
          sleepy f L z (x+1) := by
        rw [ih L (x+1) h]
        apply sum_congr rfl
        intro j _
        rw [Nat.add_sub_add_right, show x+(j+1) = x+1+j by omega]
      rw [eq, cold f L z x h]
      have hot : sleepy f (L+1) (z+1) x =
          2048*sleepy f L z x + 8*sleepy f L z (x+1) := by simp [sleepy]
      rw [hot]
      ring

theorem inner (Q : ℕ → ℕ) (L j : ℕ) (hj : j ≤ L) :
    RetainPacked2752.Products.bin L (fun i => 2048^i * Q (L-i)) (L-j) = sleepy Q (L-j) 0 j := by
  rw [bin_eq _ _ _ (by omega), sleepy_zero,
    ← sum_range_reflect (fun i => (L-j).choose i * 2048^(L-j-i) * Q (j+i)) (L-j+1)]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ L-j := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.add_sub_cancel, Nat.choose_symm h, Nat.sub_sub_self h,
    show j+(L-j-i) = L-i by omega, mul_assoc]

theorem dots_eq (L : ℕ) (Q : ℕ → ℕ) (z : ℕ) (hz : z ≤ L) :
    dots L Q z = sleepy Q L z 0 := by
  unfold dots
  rw [bin_eq _ _ _ hz, warm Q L z 0 hz]
  apply sum_congr rfl
  intro j hj
  rw [inner Q L j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hz)]
  simp [mul_assoc]

end WalkDots
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
