import Uniform2754LightWildPass

/-! UNTESTED. In a clipped column every arrival has the same
multiplicity. Accumulate unweighted digits once for both first tags. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost Uniform2754.LightCountBill

def bareDigit (q k x : Nat) (T : Counts) (y c n e : Nat) :=
  sumTo (fun z => sumTo (fun d => T y z c d n e)
    (if z == 0 then 1 else 2)) (q+1-k-x-y)

def barePrefix (D R q k x : Nat) (T : Counts) (p : Nat → Nat → Nat) (K : Lanes) :=
  retainedSum q k x fun y a c =>
    splitPass D R q k x y a c p (bareDigit q k x T y c) K

theorem splitPrefix_wild (D R q k x r : Nat) (T : Counts)
    (p : Nat → Nat → Nat) (K : Lanes) :
    splitPrefix D R q k x (fun _ _ _ _ _ => 0) r T p K =
      r * barePrefix D R q k x T p K := by
  unfold splitPrefix barePrefix retainedSum
  apply sumScale
  intro y
  apply sumScale
  intro a
  apply sumScale
  intro c
  apply splitPass_scale
  intro n e
  unfold pooledDigit bareDigit
  apply sumScale
  intro z
  apply sumScale
  intro d
  by_cases h : r = 0 <;> simp [h]

def bareLast (q k x : Nat) (fee : Labels) :=
  sumTo (fun y => sumTo (fun z =>
    sumTo (fun a => sumTo (fun c => sumTo (fee y z a c)
      (if z == 0 then 1 else 2)) (if y == 0 then 1 else 2)) (if x == 0 then 1 else 2))
    (q+1-k-x-y)) (q+1-k-x)

theorem prefixSum_wild (q k x r : Nat) (fee : Labels) :
    prefixSum q k x (fun _ _ _ _ _ => 0) r fee = r * bareLast q k x fee := by
  unfold prefixSum bareLast
  apply sumScale
  intro y
  apply sumScale
  intro z
  apply sumScale
  intro a
  apply sumScale
  intro c
  apply sumScale
  intro d
  by_cases h : r = 0 <;> simp [h]

#print axioms splitPrefix_wild
#print axioms prefixSum_wild
end Uniform2754.LightPriceDigits
