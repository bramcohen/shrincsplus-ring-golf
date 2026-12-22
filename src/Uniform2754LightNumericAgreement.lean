import Uniform2754LightOriginSupport
import Uniform2754LightNumericBill

/-! UNTESTED. A finite comparison suffices to replace the numeric
inputs. Stage seven uses no rate and load three omits it entirely. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightRootRead Uniform2754.LightOriginFold

structure Agree (q : Nat) (A B : Inputs) : Prop where
  width : ∀ i, A.width i = B.width i
  weight : ∀ i, A.weight i = B.weight i
  base : ∀ i, ∀ g < 6, ∀ j < 2, A.base i g j = B.base i g j
  hits : ∀ i, ∀ j < 24, A.hits i j = B.hits i j
  radix : ∀ b < 7, A.radix16 b = B.radix16 b
  rate : ∀ i b, 1 ≤ b → b < 7 → A.rate i b = B.rate i b
  amount : ∀ b, 1 ≤ b → b < (if q = 3 then 7 else 8) → ∀ i, A.amount b i = B.amount b i

theorem Agree.row {q : Nat} {A B : Inputs} (h : Agree q A B)
    (P : Packed) (b : Nat) (hb : b < (if q = 3 then 7 else 8)) (i : Fin 3) :
    rows P q A b i = rows P q B b i := by
  rw [rows, rows, h.weight i]
  by_cases zero : b = 0
  · subst b
    simp only [ratio, if_pos rfl, h.width i, h.radix 0 (by decide),
      packedFold_support (h.base i) (h.hits i)]
  have pos : 1 ≤ b := by omega
  by_cases last : b = 7
  · simp only [ratio, if_neg zero, if_pos last, h.amount b pos hb i]
  · have lt : b < 7 := by split at hb <;> omega
    simp only [ratio, if_neg zero, if_neg last, h.amount b pos hb i, h.rate i b pos lt, h.radix b lt]

#print axioms Agree.row
end Uniform2754.LightNumericBill
