import Uniform2754LightInitialView
import Uniform2754LightInitFinite

/-! UNTESTED. First-term equality for the public view: `viewFirst` at a column `x` and count `y` from the root slice and the active count data only,
through `initialDigit_replace`; no `initialCell` equality is assumed. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. `viewFirst` agrees for two inputs with the same root slice, wild count, menu and lanes at stage one and counts agreeing where
the active branch reads them. -/
theorem viewFirst_eq (q : Nat) (i : Fin 3) (k : Nat) (d d' : StripInputs) (x y : Nat)
    (hr : ∀ a, d.ordinary 1 x 0 0 a 0 0 = d'.ordinary 1 x 0 0 a 0 0) (hw : d.wild 1 = d'.wild 1)
    (hm : d.menu 1 = d'.menu 1) (hl : d.lanes 1 = d'.lanes 1)
    (hroot : y = 0 → k+x ≤ q → ∀ n e, d.counts 1 x 0 0 0 0 n e = d'.counts 1 x 0 0 0 0 n e)
    (hbare : d.wild 1 ≠ 0 → ∀ c, c < (if y == 0 then 1 else 2) → ∀ z, z < q+1-k-x-y →
      ∀ e, e < (if z == 0 then 1 else 2) → ∀ n f, d.counts 1 x y z c e n f = d'.counts 1 x y z c e n f) :
    viewFirst q i k d x y = viewFirst q i k d' x y := by
  simp only [viewFirst, hw, hm, hl]
  apply sumTo_congr_lt
  intro a ha
  apply sumTo_congr_lt
  intro c hc
  have e : initialDigit q k x (fun a => d.ordinary 1 x 0 0 a 0 0) (d'.wild 1) (d.counts 1 x) y a c =
      initialDigit q k x (fun a => d'.ordinary 1 x 0 0 a 0 0) (d'.wild 1) (d'.counts 1 x) y a c := by
    funext n e
    apply initialDigit_replace
    · intro h1 h2 h3
      simp only [hr a, hroot h1 h3 n e]
    · intro hne z hz e' he'
      exact hbare (by rw [hw]; exact hne) c hc z hz e' he' n e
  rw [e]

#print axioms viewFirst_eq

end Uniform2754.LightNumericBill
