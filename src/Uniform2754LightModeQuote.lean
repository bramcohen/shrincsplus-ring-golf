import Uniform2754LightMode

/-! UNTESTED. Low-tag shortcut for the narrow mode matrix. For `i = false` and `tag < 2` every quote with
`a || c || r` set vanishes (`modeQuoteN_low_zero`), so `modeMatrixN_low` reduces `modeMatrixN u b e l R T L false
seen out tag` to the single quote with `a = c = r = false`. Only the light mode file is imported. No `sorry`. -/
namespace Uniform2754.LightMode
open Alias29.PairLite

theorem modeQuoteN_low_zero {u b : Nat} {n : Bool → Nat} {R T L : Nat} {seen a c r out : Bool}
    {tag : Nat} (ht : tag < 2) (h : (a || c || r) = true) :
    modeQuoteN u b n R T L false seen a c r out tag = 0 := by
  have h3 : ¬ (3 = tag) := by omega
  have h2 : ¬ (2 = tag) := by omega
  cases a <;> cases c <;> cases r <;> first | (simp at h; done) | simp [modeQuoteN, h3, h2]

theorem modeMatrixN_low (u b e l R T L : Nat) (seen out : Bool) (tag : Nat) (ht : tag < 2) :
    modeMatrixN u b e l R T L false seen out tag =
      modeQuoteN u b (fun a => if a then l else e) R T L false seen false false false out tag := by
  simp only [modeMatrixN]
  simp [modeQuoteN_low_zero ht]

#print axioms modeQuoteN_low_zero
#print axioms modeMatrixN_low
end Uniform2754.LightMode
