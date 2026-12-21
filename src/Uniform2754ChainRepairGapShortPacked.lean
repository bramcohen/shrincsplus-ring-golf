import Uniform2754ChainRepairGapShortBill
import Uniform2754SmallWide

namespace Uniform2754.ShortBill
open Polynomial Finset Small.Packed
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

def radix : ℕ := 2^3072
def encode (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + encode b xs * b

def row (xs : List ℕ) : ℕ[X] := xs.foldr (fun x p => C x + p * X) 0

theorem row_eval (xs : List ℕ) (b : ℕ) : (row xs).eval b = encode b xs := by
  induction xs with
  | nil => simp [row,encode]
  | cons x xs ih =>
    change (C x + row xs * X).eval b = _
    rw [eval_add,eval_C,eval_mul,eval_X,ih,encode]

theorem row_coeff (xs : List ℕ) (d : ℕ) : (row xs).coeff d = xs.getD d 0 := by
  induction xs generalizing d with
  | nil => simp [row]
  | cons x xs ih =>
    change (C x + row xs * X).coeff d = _
    cases d with
    | zero => simp
    | succ d => rw [coeff_add,coeff_C,if_neg (by omega),zero_add,coeff_mul_X,ih]; rfl

def line (m : Matrix) (a : List ℕ) (s : ℕ) :=
  row (m.getD s []) * X^s * C (a.getD s 0)

def charge (m : Matrix) (a : List ℕ) (n : ℕ) :=
  (∑ s ∈ Icc 2 n, line m a s) + line m a 0

def atRadix (m : Matrix) (a : List ℕ) (n b : ℕ) :=
  (∑ s ∈ Icc 2 n, encode b (m.getD s []) * b^s * a.getD s 0) +
    encode b (m.getD 0 []) * a.getD 0 0

theorem charge_eval (m : Matrix) (a : List ℕ) (n b : ℕ) :
    (charge m a n).eval b = atRadix m a n b := by
  rw [charge,eval_add,eval_finsetSum,atRadix]
  simp only [line,eval_mul,eval_pow,eval_X,eval_C,row_eval,pow_zero,mul_one]

theorem charge_coeff (m : Matrix) (a : List ℕ) (n d : ℕ) :
    (charge m a n).coeff d = total m a n d := by
  rw [charge,coeff_add,← lcoeff_apply,map_sum,total]
  simp only [lcoeff_apply,line,coeff_mul_C,coeff_mul_X_pow',row_coeff,term]

def fast (m : Matrix) (a xs : List ℕ) (n : ℕ) :=
  let w := atRadix m a n radix
  decide (atRadix m a n 1 < radix) &&
    (List.range (n+1)).all fun d => decide ((w >>> (3072*d)) % radix ≤ xs.getD d 0 * 2^1952)

theorem fits_of_fast {m : Matrix} {a xs : List ℕ} {n : ℕ}
    (ok : fast m a xs n = true) : fits m a xs n = true := by
  simp only [fast,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have h : (charge m a n).eval 1 < radix := by rw [charge_eval]; exact ok.1
  rw [fits,List.all_eq_true]
  intro d hd
  rw [decide_eq_true_eq,← charge_coeff,← polynomial_limb _ _ h,charge_eval]
  simpa only [limb,radix,Nat.shiftRight_eq_div_pow,pow_mul] using ok.2 d hd

#print axioms fits_of_fast
end
end Uniform2754.ShortBill
