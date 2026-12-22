import Uniform2754LightFitsRow
import Uniform2754LightLoadReceipts
import Uniform2754LightOriginSupport

/-! UNTESTED. The row at `b = 0` reads the payload only below index thirty-six: the base entries `2*g+j` with `g < 6`, `j < 2` and the hits
`12+j` with `j < 24`. Two payloads agreeing there give the same certificate, by `packedFold_support`. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightRootRead Uniform2754.LightRowPlan Uniform2754.LightCost
open Uniform2754.LightWidthFactors Uniform2754.LightOriginFold

/-- UNTESTED. Payloads agreeing on `n < 36` give the same root row certificate. -/
theorem fitsRow_root_eq (P : Packed) (q : Nat) (v w : Payload) (i : Fin 3) (c : Nat)
    (h : ∀ n, n < 36 → v i n = w i n) : fitsRow P q v 0 i c = fitsRow P q w 0 i c := by
  have hb : ∀ g < 6, ∀ j < 2, (fixedBill q v).base i g j = (fixedBill q w).base i g j := by
    intro g hg j hj
    show v i (2*g+j) = w i (2*g+j)
    exact h _ (by omega)
  have hh : ∀ j < 24, (fixedBill q v).hits i j = (fixedBill q w).hits i j := by
    intro j hj
    show v i (12+j) = w i (12+j)
    exact h _ (by omega)
  have f := packedFold_support hb hh P q ((fixedBill q v).width i) ((fixedBill q v).radix16 0)
  have e : ratio P q (fixedBill q v) 0 i = ratio P q (fixedBill q w) 0 i := by
    simp only [ratio, ↓reduceIte, Prod.mk.injEq]
    exact ⟨f, rfl⟩
  change fitsCharge (ratio P q (fixedBill q v) 0 i) ((fixedBill q v).weight i) 0 c =
    fitsCharge (ratio P q (fixedBill q w) 0 i) ((fixedBill q w).weight i) 0 c
  rw [e]
  try rfl

#print axioms fitsRow_root_eq
end Uniform2754.LightNumericBill
