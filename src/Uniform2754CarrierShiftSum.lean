import Uniform2754CarrierShift

/-! Sum checked products with center offsets and restore a common dyadic
scale. The target list stores numerators with denominator 2^107. -/
namespace Uniform2754.CarrierPacked
open Polynomial IncompleteKronecker
noncomputable section
set_option exponentiation.threshold 512

structure Part (n : ℕ) where
  i : ℕ
  scale : ℕ
  N : ℕ
  P : Bi
  V : Bi
  k : ℕ
  cap : ℕ
  sound : ∀ q, q+i < n → charge N q P V ≤ (tree k cap).coeff q

variable {n : ℕ}

def Part.cost (p : Part n) (q : ℕ) :=
  if p.i ≤ q then charge p.N (q-p.i) p.P p.V * p.scale else 0

def Part.poly (p : Part n) := (tree p.k p.cap * C p.scale) * X^p.i

theorem Part.bound (p : Part n) (q : ℕ) (hq : q < n) :
    p.cost q ≤ p.poly.coeff q := by
  rw [cost,poly,coeff_mul_X_pow']
  split
  · rw [coeff_mul_C]
    exact Nat.mul_le_mul_right _ (p.sound _ (by omega))
  · exact Nat.le_refl _

def total : List (Part n) → Polynomial ℕ
  | [] => 0
  | p::ps => p.poly + total ps

def evaluate (x : ℕ) : List (Part n) → ℕ
  | [] => 0
  | p::ps => readTree x p.k p.cap * p.scale * x^p.i + evaluate x ps

theorem total_eval (x : ℕ) (ps : List (Part n)) :
    (total ps).eval x = evaluate x ps := by
  induction ps with
  | nil => simp [total,evaluate]
  | cons p ps ih => simp only [total,Part.poly,eval_add,eval_mul,eval_pow,eval_X,eval_C,readTree_eq,ih,evaluate]

theorem costs (ps : List (Part n)) (q : ℕ) (hq : q < n) :
    (ps.map (fun p => p.cost q)).sum ≤ (total ps).coeff q := by
  induction ps with
  | nil => simp [total]
  | cons p ps ih =>
    rw [total,coeff_add,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (p.bound q hq) ih

def goal : List ℕ → Polynomial ℕ
  | [] => 0
  | a::as => C (a*2^277) + goal as * X

def target (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::as => a*2^277 + target x as * x

theorem goal_eval (x : ℕ) (v : List ℕ) : (goal v).eval x = target x v := by
  induction v with
  | nil => simp [goal,target]
  | cons a as ih => simp [goal,target,ih]

theorem goal_coeff (v : List ℕ) (q : ℕ) :
    (goal v).coeff q = v[q]?.getD 0 * 2^277 := by
  induction v generalizing q with
  | nil => simp [goal]
  | cons a as ih =>
    cases q with
    | zero => rw [goal,coeff_add,coeff_C_zero,coeff_mul_X_zero,add_zero]; rfl
    | succ q => rw [goal,coeff_add,coeff_C,if_neg (by omega),zero_add,coeff_mul_X,ih]; rfl

def acceptsTotal (b : ℕ) (ps : List (Part n)) (v : List ℕ) :=
  decide (evaluate 1 ps < base b) && decide (target 1 v < base b) &&
    check b n (evaluate (base b) ps % (base b)^n) (target (base b) v)

theorem acceptedTotal {b : ℕ} {ps : List (Part n)} {v : List ℕ}
    (ok : acceptsTotal b ps v = true) (q : ℕ) (hq : q < n) :
    (ps.map (fun p => p.cost q)).sum ≤ v[q]?.getD 0 * 2^277 := by
  simp only [acceptsTotal,Bool.and_eq_true,decide_eq_true_eq,← total_eval,← goal_eval] at ok
  refine (costs ps q hq).trans ?_
  rw [← goal_coeff,← kron_decode _ _ ok.1.1 q,← kron_decode _ _ ok.1.2 q]
  have m := ok.2
  rw [check,mask_eq] at m
  have h := accepted m q hq
  have e := digit_eq b n ((total ps).eval (base b)) 0 q hq
  simp only [digit,pow_zero,Nat.div_one,mul_zero,zero_add] at e
  rw [limb,e] at h
  exact h

#print axioms acceptedTotal
end
end Uniform2754.CarrierPacked
