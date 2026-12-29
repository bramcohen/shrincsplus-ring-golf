import Uniform2752InteriorBandPriceMatch
import Uniform2752InteriorBandTariffCheck

/-! The concrete Fold tariff and pricing constants agree.
Only the length check, the direct lower bound and the marker
upper bounds are needed from the slot tables. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
open Uniform2752InteriorBandTariff Uniform2752InteriorBandTariffCheck
set_option autoImplicit false

theorem matched : Matched TK PK := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,by decide,by decide,by decide,by decide,by decide,by decide⟩
  intro i hi
  interval_cases i <;> decide +kernel

theorem numerator_pos (q c : ℕ) (y : List ℕ) (lo : 0 < y.getD 0 0 + y.getD 1 0) :
    0 < Fees.numerator PK (tariff TK q c) y := by
  unfold Fees.numerator
  have := matched.w
  have := matched.d
  positivity

theorem marker_cap (y : List ℕ) (le : ∀ x ∈ y, x ≤ PK.unit) (i : ℕ) :
    (y.drop 2).getD i 0 ≤ PK.unit := by
  by_cases hi : i < (y.drop 2).length
  · rw [List.getD_eq_getElem _ _ hi]
    exact le _ (List.mem_of_mem_drop (List.getElem_mem hi))
  simp [List.getD,List.getElem?_eq_none (not_lt.mp hi)]

theorem ready {q c : ℕ}
    (len : (polynomial TK q c).length =
      (Uniform2752InteriorBandTariff.split TK q 3 [] [] c 128).length) :
    Words.complete TK q c = true := beq_iff_eq.mpr len

#print axioms matched
#print axioms numerator_pos
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
