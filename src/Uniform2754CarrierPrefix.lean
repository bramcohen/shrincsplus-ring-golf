import Uniform2754CarrierFastTree

/-! Validate a load prefix without storing any higher coefficients. -/
namespace Uniform2754.CarrierPacked
open Polynomial IncompleteKronecker
noncomputable section

def prefixCheck (b L N n : ℕ) (p v : ℕ → ℕ → ℕ) (cap : ℕ → ℕ) : Bool :=
  let B := base b
  decide (p 1 1 * v 1 1 < B) &&
  decide (cap 1 < B) &&
  decide (p 1 B * v 1 B < B^L) &&
  check b n (extract B L N (p (B^L) B) (v (B^L) B) % B^n) (cap B)

theorem prefix_bound {N n b L : ℕ} {P V : Bi} {Q : Polynomial ℕ}
    (ok : prefixCheck b L N n (atXY P) (atXY V) (fun x => Q.eval x) = true)
    (q : ℕ) (hq : q < n) : charge N q P V ≤ Q.coeff q := by
  simp only [prefixCheck,Bool.and_eq_true,decide_eq_true_eq,extract,← atXY_mul] at ok
  rw [charge_eq]
  have h := ok.2
  rw [row _ _ _ _ ok.1.2,check,mask_eq] at h
  have small : ((P*V).coeff N).eval 1 < base b := by
    rw [← line_coeff]
    exact lt_of_le_of_lt (coeff_le_eval_one _ _) ok.1.1.1
  rw [← kron_decode _ _ small q,← kron_decode _ _ ok.1.1.2 q]
  have e := digit_eq b n (((P*V).coeff N).eval (base b)) 0 q hq
  simp only [digit,pow_zero,Nat.div_one,mul_zero,zero_add] at e
  have le := accepted h q hq
  rw [limb,e] at le
  exact le

theorem prefix_grid {N n b L d k c : ℕ} {p v : List ℕ}
    (ok : prefixCheck b L N n (fun x y => fastGrid d x y p)
      (fun x y => fastGrid d x y v) (fun x => fastTree x k c) = true)
    (q : ℕ) (hq : q < n) : charge N q (grid d p) (grid d v) ≤ (tree k c).coeff q := by
  apply prefix_bound (b := b) (L := L) _ q hq
  simpa only [prefixCheck,grid_eq,readTree_eq,fast_grid_eq,fast_eq] using ok

#print axioms prefix_grid
end
end Uniform2754.CarrierPacked
