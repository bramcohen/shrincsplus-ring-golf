import Mathlib.Data.Nat.Basic

namespace Uniform2752LawRebuild
set_option autoImplicit false

def exponent (M w : Nat) := Nat.log2 M + 1 - w
def code (v e w : Nat) := v / 2^e + if v = 0 then 0 else 2^w

theorem fits (v M w : Nat) (hv : v ≤ M) :
    v / 2^(exponent M w) < 2^w := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [← Nat.pow_add]
  exact lt_of_le_of_lt hv (lt_of_lt_of_le (show M < 2^(Nat.log2 M+1) from Nat.lt_log2_self)
    (Nat.pow_le_pow_right (by decide) (by unfold exponent; omega)))

theorem enclosure (v M w cap : Nat) (hv : v ≤ M) (hw : 0 < w)
    (hc : M ≤ cap) :
    let e := exponent M w
    let x := code v e w
    let a := x % 2^w * 2^e
    let b := a + x / 2^w * (2^e-1)
    a ≤ v ∧ v ≤ b ∧ b ≤ 2*cap := by
  dsimp only
  by_cases hz : v = 0
  · subst v
    simp [code]
  let e := exponent M w
  have lt := fits v M w hv
  have bound : 2^e ≤ M := by
    have low := Nat.log2_self_le (show M ≠ 0 by omega)
    exact le_trans (Nat.pow_le_pow_right (by decide) (by unfold e exponent; omega)) low
  have d : code v e w / 2^w = 1 := by
    have add := Nat.add_mul_div_right (v / 2^e) 1 (Nat.two_pow_pos w)
    rw [Nat.one_mul, Nat.div_eq_of_lt lt, Nat.zero_add] at add
    rw [code, if_neg hz]
    exact add
  have r : code v e w % 2^w = v / 2^e := by
    have a := Nat.mod_add_div (code v e w) (2^w)
    rw [d, Nat.mul_one] at a
    exact Nat.add_right_cancel (a.trans (show code v e w = v / 2^e + 2^w by simp [code,hz]))
  rw [d, r, Nat.one_mul]
  have h := Nat.mod_add_div' v (2^e)
  have hm := Nat.mod_lt v (Nat.two_pow_pos e)
  change v / 2^e * 2^e ≤ v ∧ v ≤ v / 2^e * 2^e + (2^e-1) ∧
    v / 2^e * 2^e + (2^e-1) ≤ 2*cap
  omega

def pack (w : Nat) (Y : List Nat) :=
  let e := exponent (Y.foldl max 0) w
  Y.foldr (fun v acc => code v e w + (acc <<< (w+1))) e

def invert (X : Array Nat) (b : Nat) :=
  (Array.range 16).map fun i =>
    if i &&& b == 0 then X[i]?.getD 0 - X[i+b]?.getD 0 else X[i]?.getD 0

def leaf (P : Array Nat) (den H w : Nat) :=
  (List.range H).foldr (fun h acc =>
    let raw := P.map fun x => (x >>> (800*h)) % 2^800
    let exacts := [8,4,2,1].foldl invert raw
    let Y := exacts.toList.map fun x => ((x <<< 320)+(den-1))/den
    pack w Y + (acc <<< (16*(w+1)+9))) 0

#print axioms fits
#print axioms enclosure
end Uniform2752LawRebuild
