import Uniform2754LightActiveSplits
import Uniform2754LightPooledCounts

/-! UNTESTED. Collect the nonzero pooled arrivals at each n before
reading the continuation lanes. Only the fixed-k lane reader is needed. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightBillFold Uniform2754.LightCountBill

def splitPass (D R q k x y a c : Nat) (p T : Nat → Nat → Nat) (K : Lanes) :=
  let f := fun n =>
    let j := min y (q-x-(k+n))
    splitPrice q k x n j p (T n) (K n) a (if j = 0 then 0 else c)
  if k+x ≤ q then bill D R q k x f
  else D^q * R^(q-k) * f 0

theorem splitPass_eq (D R q k x y a c : Nat) (p T : Nat → Nat → Nat) (K : Lanes) :
    splitPass D R q k x y a c p T K = lanePass D R q k x y a c p T K := by
  simp only [splitPass, splitPrice_eq, lanePass]

def splitPrefix (D R q k x : Nat) (ordinary : Labels) (wild : Nat) (T : Counts)
    (p : Nat → Nat → Nat) (K : Lanes) :=
  retainedSum q k x fun y a c =>
    splitPass D R q k x y a c p (pooledDigit q k x ordinary wild T y a c) K

#print axioms splitPass_eq
end Uniform2754.LightPriceDigits
