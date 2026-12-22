import Uniform2754LightFitRootPrefix
import Uniform2754LightFitAmountMono
import Uniform2754LightFitCapMono

/-! UNTESTED. Transfer of a row certificate from a local payload and cap to the actual payload and a larger cap: at `b = 0` by agreement
of the payloads below thirty-six (`fitsRow_root_eq`), at `b > 0` by one amount upper bound (`fitsRow_of_amount_le`), then cap slack
(`fitsRow_cap_mono`). No full payload equality. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightRootRead Uniform2754.LightRowPlan Uniform2754.LightCost
open Uniform2754.LightWidthFactors

/-- UNTESTED. The local certificate `w`, `c` gives the actual certificate `v`, `c'`. -/
theorem fitsRow_local (P : Packed) (q : Nat) (v w : Payload) (b : Nat) (i : Fin 3) (c c' : Nat) (hc : c ≤ c')
    (hroot : b = 0 → ∀ n, n < 36 → v i n = w i n)
    (hamount : 0 < b → v i (35+b) ≤ w i (35+b))
    (h : fitsRow P q w b i c = true) : fitsRow P q v b i c' = true := by
  have h1 : fitsRow P q v b i c = true := by
    by_cases h0 : b = 0
    · subst h0
      rw [fitsRow_root_eq P q v w i c (hroot rfl)]
      exact h
    · exact fitsRow_of_amount_le P q v w b (Nat.pos_of_ne_zero h0) i c (hamount (Nat.pos_of_ne_zero h0)) h
  exact fitsRow_cap_mono P q v b i c c' hc h1

#print axioms fitsRow_local
end Uniform2754.LightNumericBill
