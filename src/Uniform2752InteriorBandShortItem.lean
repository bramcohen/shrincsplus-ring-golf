import Uniform2752InteriorBandShortEntry
import Uniform2752InteriorBandGapRef

/-! Identify the physical fields of a short menu item. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef
open scoped Classical
noncomputable section
set_option autoImplicit false

def need (caps : List ℕ) (S : Finset Arc) :=
  mandatory caps (images (intervals 0 (encoded S)))
    (Uniform2752InteriorBandSieveBinsRef.eta (Large.Profile.profile S).a (Large.Profile.profile S).z)

theorem item_mem {S : Finset Arc} (h : Large.Profile.Valid S)
    (small : S.card ≤ 5) (gap : (missing S).card ≤ 36)
    (keep : S.card = 3 → (missing S).card ≠ 0) (E : Finset Arc) (caps : List ℕ) :
    shortKey S E ∈ binKeys ∧
    (S.card,(missing S).card,need caps S) ∈ menuOf caps (shortKey S E) := by
  have e := menu_entry (short_entry h small gap keep E) caps
  have len : (encoded S).length = S.card := by rw [encoded,List.length_map,length_ordered]
  obtain ⟨a,z,_⟩ := tags_eq h
  simpa only [Uniform2752InteriorBandSieveShortRef.profile,len,gap_eq h,a,z,need] using e

theorem key_fields {S : Finset Arc} (h : Large.Profile.Valid S) (E : Finset Arc) :
    (shortKey S E).2.2.2.1 = Large.Profile.col S ∧
    Family.premium S = ((shortKey S E).2.2.2.2 : ℚ) / 91 := by
  obtain ⟨a,z,l⟩ := tags_eq h
  change colOf (encoded S) = _ ∧ Family.premium S = (feeOf (encoded S) : ℚ) / 91
  rw [colOf,feeOf,l,z,a,premium h]
  exact ⟨rfl,rfl⟩

#print axioms item_mem
#print axioms key_fields
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
