import Uniform2752InteriorBandScaled
import Uniform2752InteriorBandActual

/-! Read the prescription of any finite set of marker sites as
a list of weights, keeping its full product of allowances. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
open Finset Columns.Fanout Grid Uniform2752InteriorBandTariff
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X : Type} (k : X → Key) (S : Finset X)

def word := S.toList.map (weight k)

theorem word_regular : Parts.regular (word k S) := by
  intro b hb
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
  rw [weight,Parts.inverse]

theorem word_shape : vector (word k S) = shape k S := by
  apply vector_eq
  intro b
  rw [word,List.count_eq_length_filter,List.filter_map,List.length_map,
    ← List.toFinset_card_of_nodup ((nodup_toList S).filter _)]
  congr 1
  ext x
  simp [Function.comp_def]

theorem word_product (f : ℕ → ℚ) :
    ((word k S).map code |>.map f).prod = ∏ x ∈ S, f (kind (k x)).val := by
  simp [word,Function.comp_def,weight,Fees.code_width]

#print axioms word_shape
#print axioms word_product
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
