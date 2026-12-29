import RetainTariff2752
import RetainDots2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
open Finset
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open RetainPacked2752.Products
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem support (f : ℕ → ℕ) (d : ℕ) (hf : ∀ y, d < y → f y = 0) (n y : ℕ)
    (h : d+n < y) : liftPoly f n y = 0 := by
  induction n generalizing y with
  | zero => exact hf y (by omega)
  | succ n ih =>
    cases y with
    | zero => omega
    | succ y => rw [liftPoly, ih _ (by omega), ih _ (by omega), mul_zero, mul_zero, add_zero]

theorem adjoint_step (f g : ℕ → ℕ) (n d : ℕ) (hz : liftPoly f n (d+1) = 0) :
    ∑ y ∈ range (d+1+1), liftPoly f (n+1) y * g y =
      ∑ y ∈ range (d+1), liftPoly f n y * (2048*g y + 8*g (y+1)) := by
  rw [sum_range_succ']
  have eq : ∑ y ∈ range (d+1), liftPoly f (n+1) (y+1) * g (y+1) =
      (∑ y ∈ range (d+1), liftPoly f n (y+1) * (2048*g (y+1))) +
      ∑ y ∈ range (d+1), liftPoly f n y * (8*g (y+1)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [liftPoly]
    ring
  rw [eq, liftPoly]
  have base := sum_range_succ' (fun y => liftPoly f n y * (2048*g y)) (d+1)
  rw [sum_range_succ, hz, zero_mul, add_zero] at base
  simp only [mul_add, sum_add_distrib]
  rw [base]
  ring

theorem adjoint (f g : ℕ → ℕ) (d : ℕ) (hf : ∀ y, d < y → f y = 0) (n x : ℕ) :
    ∑ y ∈ range (d+n+1), liftPoly f n y * g (x+y) =
      ∑ y ∈ range (d+1), f y * sleepy g n n (x+y) := by
  induction n generalizing x with
  | zero => simp [liftPoly, sleepy]
  | succ n ih =>
    have h := adjoint_step f (fun y => g (x+y)) n (d+n)
      (support f d hf n _ (by omega))
    rw [show d+(n+1)+1 = d+n+1+1 by omega, h]
    have step (y : ℕ) : sleepy g (n+1) (n+1) (x+y) =
        2048*sleepy g n n (x+y) + 8*sleepy g n n (x+1+y) := by
      rw [show x+1+y = x+y+1 by omega]
      simp [sleepy]
    have dist (u v w : ℕ) : u*(2048*v+8*w) = 2048*(u*v)+8*(u*w) := by ring
    have plus (y : ℕ) : x+(y+1) = x+1+y := by omega
    simp only [step, plus, dist, sum_add_distrib, ← mul_sum]
    rw [ih x, ih (x+1)]

theorem front_dot (D a : ℕ) (B : Tickets) (v : ℕ) (g : ℕ → ℕ) (x : ℕ) :
    (∑ y ∈ range (D+a+1), front D a B v y * g (x+y)) =
      ∑ i ∈ range (a+1), RetainPacked2752.descend a i *
        ∑ y ∈ range (D+i+1), B v i y * sleepy g (a-i) (a-i) (x+y) := by
  simp only [front, add_eq, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  let f := front.padTicket D B v i
  have hf (y : ℕ) (hy : D+i < y) : f y = 0 := by
    simp only [f, front.padTicket, if_neg (not_le.mpr hy)]
  have eq := adjoint f g (D+i) hf (a-i) x
  rw [show D+i+(a-i) = D+a by omega] at eq
  simp only [mul_assoc, ← mul_sum]
  rw [eq]
  apply congrArg (RetainPacked2752.descend a i * ·)
  apply sum_congr rfl
  intro y hy
  rw [show f y = B v i y from if_pos (Nat.le_of_lt_succ (mem_range.mp hy))]

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
