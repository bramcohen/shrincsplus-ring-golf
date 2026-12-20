import Uniform2754CarrierRestore
import Mathlib.Data.Nat.Choose.Sum

/-! After the rank contraction, collect equal displacements v before
multiplying by (1+X)^v. The output is one packed moment row. -/
namespace Uniform2754.CarrierDerivative
open Finset Polynomial IncompleteKronecker
noncomputable section

def scatter (V B : ℕ) (z : ℕ → ℕ → ℕ) :=
  ∑ v ∈ range (V+1), (∑ x ∈ range (V-v+1), z v x * B^x) * (B+1)^v

def spread (V y : ℕ) (z : ℕ → ℕ → ℕ) :=
  ∑ v ∈ range (V+1), ∑ x ∈ range (V-v+1), ∑ r ∈ range (v+1),
    if y = x+r then z v x * v.choose r else 0

def scatterPoly (V : ℕ) (z : ℕ → ℕ → ℕ) : ℕ[X] :=
  ∑ v ∈ range (V+1), (∑ x ∈ range (V-v+1), C (z v x) * X^x) * (X+1)^v

theorem scatter_eval (V B : ℕ) (z : ℕ → ℕ → ℕ) :
    (scatterPoly V z).eval B = scatter V B z := by
  simp only [scatterPoly,scatter,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_add,eval_one]

theorem scatter_coeff (V y : ℕ) (z : ℕ → ℕ → ℕ) :
    (scatterPoly V z).coeff y = spread V y z := by
  rw [scatterPoly,spread,finsetSum_coeff]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_mul,finsetSum_coeff,add_pow]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,finsetSum_coeff]
  refine sum_congr rfl fun r _ => ?_
  have eq : C (z v x) * (X : ℕ[X])^x * (X^r * 1^(v-r) * (v.choose r : ℕ[X])) =
      C (z v x * v.choose r) * X^(x+r) := by
    have cast : C (v.choose r) = (v.choose r : ℕ[X]) := by
      simpa only [Nat.cast_id] using (map_natCast (C : ℕ →+* ℕ[X]) (v.choose r))
    rw [map_mul,cast,pow_add,one_pow]
    ring
  rw [eq,coeff_C_mul_X_pow]

theorem scatter_read {V B : ℕ} (z : ℕ → ℕ → ℕ) (cap : scatter V 1 z < B) (y : ℕ) :
    scatter V B z / B^y % B = spread V y z := by
  rw [← scatter_eval,← scatter_coeff]
  exact kron_decode _ _ (by rwa [scatter_eval]) y

def fastScatter (V B : ℕ) (z : ℕ → ℕ → ℕ) :=
  total (fun v => total (fun x => z v x * B^x) (V-v+1) * (B+1)^v) (V+1)

theorem fastScatter_eq (V B : ℕ) (z : ℕ → ℕ → ℕ) :
    fastScatter V B z = scatter V B z := by
  simp only [fastScatter,total_eq,scatter]

#print axioms scatter_read
end
end Uniform2754.CarrierDerivative
