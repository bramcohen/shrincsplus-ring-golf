import Uniform2754LateProductPeakRaw

namespace Uniform2754.LateProduct

def bankOf (n u c : Nat) :=
  (List.range ((n+1)*8)).map fun i =>
    let a := i/8
    let h := (i/2)%4
    rawPrice n u c (min a h) (min a (h+i%2)) a

def cached (n u c j : Nat) (o : Bool) (r p q z : Nat) :=
  let a := min n (j+r)
  let h := (if o then 1 else 0) + p + q
  (bankOf n u c).getD (8*a + 2*h + if c=0 then z else 0) 0

def fastPeak (n u c : Nat) (a : Params) (j : Nat) (o : Bool) :=
  upto (fun r => upto (fun p => upto (fun q => upto (fun z =>
    if p+q+z ≤ r then
      ceilRatio (cached n u c j o r p q z * 2^(20 + 22*(r+p+q+z)))
        (divisor a r p q z)
    else 0) 1) 1) 1) n


theorem cached_eq (n u c j : ℕ) (o : Bool) (r p q z : ℕ)
    (hp : p ≤ 1) (hq : q ≤ 1) (hz : z ≤ 1) :
    cached n u c j o r p q z = atProfile n u c j o r p q z := by
  let a := min n (j+r)
  let h := (if o then 1 else 0) + p + q
  let t := if c=0 then z else 0
  let i := 8*a + 2*h + t
  have ha : a ≤ n := Nat.min_le_left _ _
  have hh : h ≤ 3 := by unfold h; split <;> omega
  have ht : t ≤ 1 := by unfold t; split <;> omega
  have hi : i < (n+1)*8 := by unfold i; omega
  have ea : i/8 = a := by unfold i; omega
  have eh : i/2%4 = h := by unfold i; omega
  have et : i%2 = t := by unfold i; omega
  change (bankOf n u c).getD i 0 = rawPrice n u c (min a h) (min a (h+t)) a
  simp [bankOf,List.getD,hi,ea,eh,et]

theorem upto_congr {f g : ℕ → ℕ} {m : ℕ} (h : ∀ i ≤ m, f i = g i) :
    upto f m = upto g m := by
  induction m with
  | zero => exact h 0 (by decide)
  | succ m ih =>
    rw [upto,upto,ih (fun i hi => h i (by omega)),h (m+1) (Nat.le_refl _)]

theorem fastPeak_eq (n u c : ℕ) (a : Params) (j : ℕ) (o : Bool) :
    fastPeak n u c a j o = peak n u c a j o := by
  unfold fastPeak peak
  refine upto_congr fun r _ => upto_congr fun p hp => upto_congr fun q hq =>
    upto_congr fun z hz => ?_
  rw [cached_eq _ _ _ _ _ _ _ _ _ hp hq hz]

#print axioms fastPeak_eq
end Uniform2754.LateProduct
