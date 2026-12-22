import Uniform2754LightTraceCheck

/-! UNTESTED. Save an optional subtotal per stage and strip.
Only the supplied subtotals need checking. Unstored ones are evaluated
by the receipt and never compared to a duplicate calculation. -/
namespace Uniform2754.LightNumericBill

abbrev StripCache := Nat → Fin 3 → Nat → Option Nat
abbrev StripFamily := Fin 3 → Nat → JointStrip

def fillStrips (q : Nat) (f : StripFamily) (cache : StripCache) : Strips :=
  fun b i k => match cache b i k with
    | some v => v
    | none => traceSum q i k ((f i k).inputs k) b

def testSaved (q : Nat) (i : Fin 3) (k : Nat) (d : JointStrip) (cache : StripCache) :=
  (List.range 7).all fun j =>
    match cache (j+1) i k with
    | some v => decide (v = traceSum q i k (d.inputs k) (j+1))
    | none => true

theorem traceCheck_fill (q : Nat) (i : Fin 3) (k : Nat) (f : StripFamily) (cache : StripCache)
    (price : (f i k).priceCheck q i k = true)
    (ok : testSaved q i k (f i k) cache = true) :
    (f i k).traceCheck q i k (fillStrips q f cache) = true := by
  apply JointStrip.traceCheck_of_parts _ _ _ _ _ price
  intro b lo hi
  simp only [testSaved, List.all_eq_true, List.mem_range] at ok
  have h := ok (b-1) (by omega)
  rw [show b-1+1 = b by omega] at h
  cases eq : cache b i k with
  | none => simp only [fillStrips, eq]
  | some v => simpa only [fillStrips, eq, decide_eq_true_eq] using h

theorem no_saved (q : Nat) (i : Fin 3) (k : Nat) (d : JointStrip) :
    testSaved q i k d (fun _ _ _ => none) = true := by
  simp [testSaved]

#print axioms traceCheck_fill
end Uniform2754.LightNumericBill
