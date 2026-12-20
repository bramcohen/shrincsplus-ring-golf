import Uniform2754CarrierPrefix

/-! Pair each input with its own shift polynomial, then add the prefix
charges. Only univariate products are needed for this check. -/
namespace Uniform2754.CarrierPacked
open Polynomial IncompleteKronecker
noncomputable section

def paired (d S : ℕ) (x : ℕ) := tree d (x%S) * tree d (x/S)

def pairEval (d S y : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => fastTree y d (x%S) * fastTree y d (x/S) + pairEval d S y xs

theorem pairEval_eq (d S y : ℕ) (xs : List ℕ) :
    (xs.map (paired d S)).sum.eval y = pairEval d S y xs := by
  induction xs with
  | nil => simp [pairEval]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,eval_add,ih,paired,eval_mul,pairEval,
      fast_eq,fast_eq,readTree_eq,readTree_eq]

def fitsPrefix (b n : ℕ) (p cap : ℕ → ℕ) :=
  decide (p 1 < base b) && decide (cap 1 < base b) &&
  check b n (p (base b) % base b ^ n) (cap (base b))

theorem fitsPrefix_bound {n b : ℕ} {P Q : Polynomial ℕ}
    (ok : fitsPrefix b n (fun x => P.eval x) (fun x => Q.eval x) = true)
    (q : ℕ) (hq : q < n) : P.coeff q ≤ Q.coeff q := by
  simp only [fitsPrefix,Bool.and_eq_true,decide_eq_true_eq] at ok
  have h := ok.2
  rw [check,mask_eq] at h
  rw [← kron_decode _ _ ok.1.1 q,← kron_decode _ _ ok.1.2 q]
  have e := digit_eq b n (P.eval (base b)) 0 q hq
  simp only [digit,pow_zero,Nat.div_one,mul_zero,zero_add] at e
  have le := accepted h q hq
  rw [limb,e] at le
  exact le

theorem pairs_checked {b n d S k c : ℕ} {xs : List ℕ}
    (ok : fitsPrefix b n (fun x => pairEval d S x xs) (fun x => fastTree x k c) = true)
    (q : ℕ) (hq : q < n) :
    (xs.map (paired d S)).sum.coeff q ≤ (tree k c).coeff q := by
  apply fitsPrefix_bound (b := b) _ q hq
  simpa only [fitsPrefix,pairEval_eq,readTree_eq,fast_eq] using ok

#print axioms pairs_checked
end
end Uniform2754.CarrierPacked
