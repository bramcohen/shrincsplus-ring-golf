import Uniform2754CarrierThirdTable
import Uniform2754CarrierMomentMass

/-! Read the day-24 moment at fixed current reuse t as a polynomial
in future reuse. Evaluation agrees with the physical two-block moment. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
open Finset Polynomial _root_.Uniform2754.CarrierThird
noncomputable section
set_option maxHeartbeats 1600000

def column (P : BiQ) (t : ℕ) :=
  ∑ x ∈ range (P.natDegree+1), C ((P.coeff x).coeff t) * X^x

theorem read_column (P : BiQ) (t x : ℕ) :
    (column P t).coeff x = (P.coeff x).coeff t := by
  rw [column,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,sum_ite_eq,mem_range]
  split
  · rfl
  · rename_i h
    rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < x),coeff_zero]

theorem eval_column (P : BiQ) (t : ℕ) (y : ℚ) :
    (column P t).eval y = (P.eval (C y)).coeff t := by
  rw [column,eval_finsetSum,eval_eq_sum_range (p := P),finsetSum_coeff]
  refine sum_congr rfl fun x _ => ?_
  rw [eval_mul,eval_C,eval_pow,eval_X,← map_pow,coeff_mul_C]

def source (p : Census) := TwoPool.moment A B (D+2*S) D p

theorem source_eval (p : Census) (y : ℚ) :
    (source p).eval (C y) = Moments.two p y := by
  have h : C (1/3:ℚ) * 3 = (1 : ℚ[X]) := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg (C : ℚ → ℚ[X]) (show (1/3:ℚ)*3=1 by norm_num)
  have d : D.eval (C y) = C (1/3:ℚ)*X+C (1+y/3) := by
    simp only [D,scalar,RingHom.comp_apply,eval_mul,eval_add,eval_C,eval_X,
      eval_ofNat,show y/3 = 1/3*y by ring,map_add,map_one,map_mul,mul_add,h]
    ring
  have c : (D+2*S).eval (C y) = X+C (1+y/3) := by
    rw [eval_add,d]
    simp only [S,scalar,RingHom.comp_apply,eval_mul,eval_C,eval_ofNat]
    calc
      _ = (C (1/3:ℚ)*3)*X + C (1+y/3) := by ring
      _ = _ := by rw [h,one_mul]
  simp only [source,TwoPool.moment,eval_mul,eval_pow,c,d,A,B,eval_add,eval_one,
    eval_X,eval_C,Moments.two,map_pow,map_add,map_one]
  ring

theorem project_eval (Z : Finset Census) (T : Table) (t : ℕ) (y : ℚ) :
    (column (TwoPool.project Z T) t).eval y =
      (∑ p ∈ Z, C (T p) * Moments.two p y).coeff t := by
  rw [eval_column,TwoPool.project,eval_finsetSum]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [eval_mul,← source_eval]
  simp [scalar,source]

#print axioms project_eval
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
