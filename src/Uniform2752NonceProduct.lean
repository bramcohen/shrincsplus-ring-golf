import Uniform2752NonceOverwrite

/-! Product measure after fixing the opposite-site labels. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000

open Uniform2752.Reader.PM (Nonces)
open Short2755.Primary.RootGame.FitsCert (P)
variable {I Y : Type} [Fintype I] [DecidableEq I] [DecidableEq Y]

def law (x : Word → I) (i : I) : ℝ :=
  ((univ.filter (fun a => x a = i)).card : ℝ) / Fintype.card Word

theorem lawNonneg (x : Word → I) (i : I) : 0 ≤ law x i := by unfold law; positivity

theorem sumByLaw (x : Word → I) (f : I → ℝ) :
    (∑ a : Word, f (x a)) = Fintype.card Word * ∑ i, law x i * f i := by
  have pos : (Fintype.card Word : ℝ) ≠ 0 := by norm_num [Word,Fintype.card_bitVec]
  rw [← sum_fiberwise (s := univ) (g := x) (f := fun a => f (x a)),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have e : ∑ a ∈ univ.filter (fun a => x a = i), f (x a) =
      ∑ _a ∈ univ.filter (fun a => x a = i), f i :=
    sum_congr rfl fun a h => congrArg f (mem_filter.mp h).2
  rw [e,sum_const,nsmul_eq_mul,law]
  field_simp

theorem lawTotal (x : Word → I) : ∑ i, law x i = 1 := by
  have h := sumByLaw x (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  have pos : (Fintype.card Word : ℝ) ≠ 0 := by norm_num [Word,Fintype.card_bitVec]
  exact mul_left_cancel₀ pos (h.symm.trans (mul_one _).symm)

theorem pairSum (x y : Word → I) (f : I → I → ℝ) :
    (∑ a : Word, ∑ b : Word, f (x a) (y b)) =
    Fintype.card Word * (Fintype.card Word * ∑ i, ∑ j, law x i * law y j * f i j) := by
  rw [sumByLaw x (fun i => ∑ b : Word, f i (y b))]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sumByLaw y (f i),mul_left_comm (law x i),mul_sum]
  simp only [mul_sum,mul_assoc]

theorem differentPrice {p : P} (i j : Nonces p) (ne : i ≠ j) (E : Tuple p → Prop)
    (x y : Tuple p → Word → I) (g : Tuple p → I → Y)
    (necessary : ∀ v a b, E (put i j v a b) →
      x v a ≠ y v b ∧ g v (x v a) = g v (y v b))
    (low : ∀ v, offDiag (law (x v)) (law (y v)) (g v) ≤ fee) :
    ((univ.filter E).card : ℝ) ≤ Fintype.card (Tuple p) * fee := by
  apply fresh i j ne
  intro v
  let test := fun r s => cost (r ≠ s ∧ g v r = g v s)
  have upper : (∑ a : Word, ∑ b : Word, cost (E (put i j v a b))) ≤
      ∑ a : Word, ∑ b : Word, test (x v a) (y v b) := by
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    unfold test cost
    by_cases e : E (put i j v a b)
    · rw [if_pos e,if_pos (necessary v a b e)]
    · rw [if_neg e]; split <;> norm_num
  rw [pairSum (x v) (y v) test] at upper
  refine upper.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  simpa [test,cost,offDiag,mul_ite] using low v

#print axioms lawNonneg
#print axioms sumByLaw
#print axioms lawTotal
#print axioms pairSum
#print axioms differentPrice
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
