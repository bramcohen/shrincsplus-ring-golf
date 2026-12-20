import Uniform2754CarrierPackedRoll
import Mathlib.Algebra.Polynomial.Coeff

/-! Contract the final roll over reuse t and input load h at once.
At fixed incoming center count i, the output load is i+h+d. The menu
uses row N-t and column d, so the coefficient at (N,q) charges load i+q. -/
namespace Uniform2754.CarrierPacked
open Polynomial Finset IncompleteKronecker
noncomputable section

def charge (N q : ℕ) (P V : Bi) : ℕ :=
  ∑ t ∈ range (N+1), ∑ h ∈ range (q+1),
    (P.coeff t).coeff h * (V.coeff (N-t)).coeff (q-h)

theorem charge_eq (N q : ℕ) (P V : Bi) :
    charge N q P V = ((P*V).coeff N).coeff q := by
  rw [charge,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,finsetSum_coeff]
  refine sum_congr rfl fun t _ => ?_
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem shift_bound {N n b L : ℕ} {P V : Bi} {Q : Polynomial ℕ}
    (ok : validate b L N n (atXY P) (atXY V) (fun x => Q.eval x) = true)
    (q : ℕ) (hq : q < n) : charge N q P V ≤ Q.coeff q := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq,extract,← atXY_mul] at ok
  rw [charge_eq]
  have h := ok.2
  rw [row _ _ _ _ ok.1.2] at h
  apply check_row _ ok.1.1.2 h q hq
  rw [← line_coeff]
  exact lt_of_le_of_lt (coeff_le_eval_one _ _) ok.1.1.1

/-- Twenty-bit records for the fixed-width arithmetic trials. -/
def field (v : ℕ) := v%1024 * 2^(v/1024%1024)

def readTree (y : ℕ) : ℕ → ℕ → ℕ
  | 0, v => field v
  | d+1, v =>
    let B := 2^(20*2^d)
    readTree y d (v%B) + y^(2^d) * readTree y d (v/B)

def tree : ℕ → ℕ → Polynomial ℕ
  | 0, v => C (field v)
  | d+1, v =>
    let B := 2^(20*2^d)
    tree d (v%B) + X^(2^d) * tree d (v/B)

theorem readTree_eq (y d v : ℕ) : (tree d v).eval y = readTree y d v := by
  induction d generalizing v with
  | zero => simp [tree,readTree]
  | succ d ih => simp only [tree,eval_add,eval_mul,eval_pow,eval_X,ih,readTree]

def grid (d : ℕ) : List ℕ → Bi
  | [] => 0
  | v::vs => C (tree d v) + X * grid d vs

def readGrid (d x y : ℕ) : List ℕ → ℕ
  | [] => 0
  | v::vs => readTree y d v + x * readGrid d x y vs

theorem grid_eq (d x y : ℕ) (vs : List ℕ) : atXY (grid d vs) x y = readGrid d x y vs := by
  induction vs with
  | nil => simp [atXY,line,grid,readGrid]
  | cons v vs ih =>
    rw [grid,readGrid,← ih,← readTree_eq]
    simp [atXY,line]

theorem checked_grid {N n b L d k c : ℕ} {p v : List ℕ}
    (ok : validate b L N n (fun x y => readGrid d x y p)
      (fun x y => readGrid d x y v) (fun x => readTree x k c) = true)
    (q : ℕ) (hq : q < n) : charge N q (grid d p) (grid d v) ≤ (tree k c).coeff q := by
  apply shift_bound (b := b) (L := L) _ q hq
  simpa only [validate,grid_eq,readTree_eq] using ok

#print axioms checked_grid
end
end Uniform2754.CarrierPacked
