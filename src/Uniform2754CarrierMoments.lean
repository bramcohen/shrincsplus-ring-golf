import Uniform2754HighSourceRollingRecurrence

/-! Two remaining blocks. X counts labels reused now. The argument y
marks labels reserved for reuse in the following block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
namespace Moments
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000

def one (p : Census) (y : ℚ) := (1+y)^(p.b+p.c) * (1+y/3)^p.d

def two (p : Census) (y : ℚ) : ℚ[X] :=
  C ((1+y)^p.a) * (Polynomial.X + C (1+y))^p.b * (Polynomial.X + C (1+y/3))^p.c *
    (C (1/3) * Polynomial.X + C (1+y/3))^p.d

def tail (p : Census) (j l : ℕ) (y : ℚ) :=
  (1+y)^(p.a+(p.b-j)) * (1+y/3)^(p.c+p.d-l)

theorem tail_step (w : Block) (p : Census) (j l : ℕ) (y : ℚ) :
    one (changed false w p j l) y = (1+y)^(w.marks-w.early) * tail p j l y := by
  simp only [one,changed,Bool.false_eq_true,if_false,add_zero,tail,pow_add]
  ring

theorem expand (p : Census) (y : ℚ) :
    two p y =
    ∑ j ∈ range (p.b+1), ∑ r ∈ range (p.c+1), ∑ s ∈ range (p.d+1),
      C ((p.b.choose j : ℚ) * p.c.choose r * p.d.choose s * (1/3:ℚ)^s *
        tail p j (r+s) y) * Polynomial.X^(j+(r+s)) := by
  unfold two
  rw [add_pow Polynomial.X (C (1+y)),mul_sum,sum_mul,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [add_pow Polynomial.X (C (1+y/3)),mul_sum,sum_mul]
  refine sum_congr rfl fun r hr => ?_
  rw [add_pow (C (1/3:ℚ) * Polynomial.X),mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have h : p.c+p.d-(r+s) = (p.c-r)+(p.d-s) := by
    simp only [mem_range] at hr hs
    omega
  simp only [tail,h,pow_add,mul_pow,map_mul,map_pow,map_natCast]
  ring

theorem coeff_two (p : Census) (y : ℚ) (t : ℕ) :
    (t.factorial : ℚ) * (two p y).coeff t =
    ∑ j ∈ range (p.b+1), ∑ l ∈ range (p.c+p.d+1),
      reuse p.b p.c p.d j l * (if j+l=t then tail p j l y else 0) := by
  rw [expand]
  simp only [finsetSum_coeff,coeff_C_mul_X_pow,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [merged p.b p.c p.d j (fun l => if j+l=t then tail p j l y else 0)]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  by_cases eq : j+(r+s)=t
  · subst t
    simp only [weight,if_true]
    ring
  simp [eq,Ne.symm eq]

def demand (p : Census) := p.b+p.c+p.d

theorem demand_next (w : Block) (p : Census) {j l : ℕ} (hj : j ≤ p.b) (hl : l ≤ p.c+p.d) :
    demand (changed false w p j l) = w.marks-w.early + (p.a+demand p-(j+l)) := by
  simp only [demand,changed,Bool.false_eq_true,if_false]
  omega

/-- A weight depending on total reuse may include the admissibility filter,
the release factor and a test on the output demand group. -/
theorem contract (p : Census) (w : Block) (y : ℚ) (f : ℕ → ℚ) :
    (∑ t ∈ range (demand p+1), f t * (1+y)^(w.marks-w.early) *
      ((t.factorial : ℚ) * (two p y).coeff t)) =
    ∑ j ∈ range (p.b+1), ∑ l ∈ range (p.c+p.d+1),
      reuse p.b p.c p.d j l * f (j+l) * one (changed false w p j l) y := by
  simp only [coeff_two,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  have m : j+l ∈ range (demand p+1) := by
    simp only [mem_range,demand] at hj hl ⊢
    omega
  rw [sum_eq_single_of_mem (j+l) m]
  · rw [if_pos rfl,tail_step]
    ring
  · intro t _ ne
    rw [if_neg (Ne.symm ne),mul_zero,mul_zero]

theorem one_eval (p : Census) (x : ℚ) :
    (two p 0).eval x = one p x := by
  simp [two,one,pow_add]
  ring

/-- Combining a fiber before the transition only needs a common upper
limit on demand. The selector f may depend on the shared policy group. -/
theorem aggregate (S : Finset Census) (T : Table) (w : Block) (y : ℚ) (f : ℕ → ℚ)
    (H : ℕ) (bound : ∀ p ∈ S, demand p ≤ H) :
    (∑ t ∈ range (H+1), f t * (1+y)^(w.marks-w.early) * (t.factorial : ℚ) *
      (∑ p ∈ S, C (T p) * two p y).coeff t) =
    ∑ p ∈ S, T p * ∑ j ∈ range (p.b+1), ∑ l ∈ range (p.c+p.d+1),
      reuse p.b p.c p.d j l * f (j+l) * one (changed false w p j l) y := by
  conv_lhs => simp only [finsetSum_coeff,coeff_C_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  conv_lhs => simp only [← mul_assoc]
  have ht (t : ℕ) : f t * (1+y)^(w.marks-w.early) * (t.factorial : ℚ) * T p *
      (two p y).coeff t =
      T p * (f t * (1+y)^(w.marks-w.early) * ((t.factorial : ℚ) * (two p y).coeff t)) := by ring
  simp only [ht,← mul_sum]
  congr 1
  rw [← contract p w y f]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ (bound p hp)))
  intro t _ out
  rw [coeff_two]
  suffices (∑ j ∈ range (p.b+1), ∑ l ∈ range (p.c+p.d+1),
      reuse p.b p.c p.d j l * (if j+l=t then tail p j l y else 0)) = 0 by rw [this,mul_zero]
  refine sum_eq_zero fun j hj => sum_eq_zero fun l hl => ?_
  have ne : j+l ≠ t := by
    simp only [mem_range,demand] at hj hl out
    omega
  rw [if_neg ne,mul_zero]

#print axioms aggregate
#print axioms contract
end
end Moments
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
