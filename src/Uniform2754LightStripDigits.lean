import Uniform2754LightFixedInputs
import Uniform2754LightBillStrips

/-! UNTESTED. Fix a width and first count. Only the count labels and
arrivals vary with the second count in the first six stages. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCountBill Uniform2754.LightPriceDigits Uniform2754.LightCost

structure StripInputs where
  ordinary : Nat → Nat → Labels
  wild : Nat → Nat
  first : Nat → Labels
  counts : Nat → Nat → Counts
  menu : Nat → Nat → Nat → Nat
  lanes : Nat → Lanes

def stripCell (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (b x : Nat) :=
  if b = 7 then prefixSum q k x (d.ordinary b x) (d.wild b) (d.first x)
  else splitPrefix (fixedRate i b) (fixedRadix16 b) q k x
    (d.ordinary b x) (d.wild b) (d.counts b x) (d.menu b) (d.lanes b)

def stripSum (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (b : Nat) :=
  sumTo (stripCell q i k d b) (q+1-k)

def checkStrips (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (s : Strips) :=
  (List.range 7).all fun j => decide (s (j+1) i k = stripSum q i k d (j+1))

theorem checkStrips_iff (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (s : Strips) :
    checkStrips q i k d s = true ↔
      ∀ b, 1 ≤ b → b ≤ 7 → s b i k = stripSum q i k d b := by
  simp only [checkStrips, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h b lo hi
    have e := h (b-1) (by omega)
    rwa [show b-1+1 = b by omega] at e
  · exact fun h j hj => h (j+1) (by omega) (by omega)

#print axioms checkStrips_iff
end Uniform2754.LightNumericBill
