import Uniform2752LateFormula
import Uniform2752LateLaneCap
import Uniform2754LateProductFast

/-! LateWords2752. Compute the rate bank directly in the required order. -/
namespace Uniform2754.LateProduct.Fast
open Alias29.Radix
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

def formulaCount (u b k d e : ℕ) (i : Bool) (r : ℕ) :=
  let o := decide (r%4 ≥ 2)
  let f := fun t => Raw.readRate (formulaRate u b e (d-e) i o t) k (r/4)
  if r%2 = 0 then f 0 else f 1 + f 2

def formulaDigit (u b k d : ℕ) (i : Bool) (p : ℕ) :=
  let L := 4*(k+d+1)
  let D := Dot.unit b (k+d)
  let x := formulaCount u b k d (p/L) i (L-1-p%L)
  ((x <<< 304) + D - 1) / D

def formulaBank : Bank := fun u b k d i =>
  Raw.digits (fun p => formulaDigit u b k d i p <<< (768*p)) ((d+1)*(4*(k+d+1)))

theorem formulaCount_eq {u b k d e r : ℕ} {i : Bool} (hb : b < 8) (hk : k+d ≤ 28)
    (he : e ≤ d) (hr : r < 4*(k+d+1)) :
    formulaCount u b k d e i r = count u b k d e i r := by
  have eq (t : ℕ) (ht : t < 3) (o : Bool) :
      Raw.readRate (formulaRate u b e (d-e) i o t) k (r/4) = K u b k e (d-e) i o t (r/4) :=
    formula_read hb (by omega) ht (by omega)
  simp only [formulaCount, count, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide)]

theorem ceilingIff (x D a : ℕ) (pos : 0 < D) :
    (x+D-1)/D ≤ a ↔ x ≤ a*D := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pos, Nat.succ_mul]
  omega

theorem digitSpec {u b k d p : ℕ} {i : Bool} (hb : b < 8) (hk : k+d ≤ 28)
    (hp : p < (d+1)*(4*(k+d+1))) :
    formulaDigit u b k d i p ≤ 2^425 ∧
      count u b k d (p/(4*(k+d+1))) i (4*(k+d+1)-1-p%(4*(k+d+1))) * 2^304 ≤
        formulaDigit u b k d i p * Dot.unit b (k+d) := by
  let L := 4*(k+d+1)
  have hL : 0 < L := by unfold L; omega
  have he : p/L ≤ d := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hL).mpr hp)
  have hr : L-1-p%L < L := by omega
  have pos : 0 < Dot.unit b (k+d) := by
    unfold Dot.unit Alias29.FastRows.radix
    split_ifs <;> positivity
  unfold formulaDigit
  try dsimp only
  rw [formulaCount_eq (u := u) (i := i) hb hk he hr, Nat.shiftLeft_eq]
  constructor
  · exact (ceilingIff _ _ _ pos).mpr (laneCap hb hk he hr)
  · exact (ceilingIff _ _ _ pos).mp le_rfl

theorem wordEncoding (u b k d : ℕ) (i : Bool) :
    formulaBank u b k d i =
      encode (2^768) ((d+1)*(4*(k+d+1))) (formulaDigit u b k d i) := by
  simp only [formulaBank, sum_digits, Nat.shiftLeft_eq, pow_mul, encode]

theorem bankOK {u b k d : ℕ} {i : Bool} (hb : b < 8) (hk : k+d ≤ 28) :
    RateOK u b k d i (formulaBank u b k d i) := by
  let L := 4*(k+d+1)
  have pos : 0 < L := by unfold L; omega
  have small (p : ℕ) (hp : p < (d+1)*L) : formulaDigit u b k d i p < 2^768 :=
    (digitSpec hb hk hp).1.trans_lt (by decide +kernel)
  rw [wordEncoding]
  constructor
  · rw [pow_mul]
    exact Uniform2754.DirectKernel.encode_lt small
  intro e he r hr
  change r < L at hr
  let p := e*L+(L-1-r)
  have hi : L-1-r < L := by omega
  have hp : p < (d+1)*L := by
    have step := Nat.mul_le_mul_right L he
    rw [Nat.succ_mul] at step
    unfold p
    omega
  have ep : p = (L-1-r)+L*e := by unfold p; rw [Nat.mul_comm L, Nat.add_comm]
  have quotient : p/L = e := by
    rw [ep, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hi, zero_add]
  have remainder : L-1-p%L = r := by
    rw [ep, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    omega
  have pay := digitSpec (u := u) (i := i) hb hk hp
  change formulaDigit u b k d i p ≤ 2^425 ∧ count u b k d (p/L) i (L-1-p%L) * 2^304 ≤
    formulaDigit u b k d i p * Dot.unit b (k+d) at pay
  rw [quotient, remainder] at pay
  have same : read (encode (2^768) ((d+1)*L) (formulaDigit u b k d i)) p =
      formulaDigit u b k d i p := by
    rw [read_eq]
    exact extract _ (by positivity) _ _ small _ hp
  change read (encode (2^768) ((d+1)*L) (formulaDigit u b k d i)) p ≤ 2^425 ∧
    count u b k d e i r * 2^304 ≤
      read (encode (2^768) ((d+1)*L) (formulaDigit u b k d i)) p * Dot.unit b (k+d)
  rw [same]
  exact pay

theorem formulaValid : ValidRates formulaBank :=
  fun _ hb hk _ => bankOK hb hk

#print axioms formulaCount_eq
#print axioms ceilingIff
#print axioms digitSpec
#print axioms wordEncoding
#print axioms bankOK
#print axioms formulaValid
end Uniform2754.LateProduct.Fast
