import Uniform2752InteriorBandPriceSpec

/-! The four grouped maxima cover the eight marker classes
and remain bounded by the same unit. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
open Uniform2752InteriorBandPrice
set_option autoImplicit false

private theorem eight (v : List ℕ) (len : v.length = 8) :
    ∃ a b c d e f g h, v = [a,b,c,d,e,f,g,h] := by
  rcases v with _ | ⟨a,v⟩ <;> simp at len
  rcases v with _ | ⟨b,v⟩ <;> simp at len
  rcases v with _ | ⟨c,v⟩ <;> simp at len
  rcases v with _ | ⟨d,v⟩ <;> simp at len
  rcases v with _ | ⟨e,v⟩ <;> simp at len
  rcases v with _ | ⟨f,v⟩ <;> simp at len
  rcases v with _ | ⟨g,v⟩ <;> simp at len
  rcases v with _ | ⟨h,v⟩ <;> simp at len
  subst v
  exact ⟨a,b,c,d,e,f,g,h,rfl⟩

theorem group_up (v : List ℕ) (len : v.length = 8) (i : ℕ) :
    v.getD i 0 ≤ (grouped v).getD ([0,0,0,0,1,1,2,3].getD i 0) 0 := by
  by_cases hi : i < 8
  · obtain ⟨a,b,c,d,e,f,g,h,rfl⟩ := eight v len
    interval_cases i <;> simp [grouped,maxList]
  simp [List.getD,List.getElem?_eq_none (show v.length ≤ i by omega)]

theorem group_le (v : List ℕ) (len : v.length = 8) (D : ℕ) (cap : ∀ i, v.getD i 0 ≤ D)
    (i : ℕ) : (grouped v).getD i 0 ≤ D := by
  by_cases hi : i < 4
  · obtain ⟨a,b,c,d,e,f,g,h,rfl⟩ := eight v len
    have b0 := cap 0
    have b1 := cap 1
    have b2 := cap 2
    have b3 := cap 3
    have b4 := cap 4
    have b5 := cap 5
    have b6 := cap 6
    have b7 := cap 7
    simp only [List.getD] at b0 b1 b2 b3 b4 b5 b6 b7
    interval_cases i <;> simp [grouped,maxList] at * <;> omega
  have len' : (grouped v).length = 4 := rfl
  simp [List.getD,List.getElem?_eq_none (show (grouped v).length ≤ i by omega)]

#print axioms group_up
#print axioms group_le
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
