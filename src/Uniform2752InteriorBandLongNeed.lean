import Uniform2752InteriorBandSmallEnds
import Uniform2752InteriorBandSieve
import Uniform2752InteriorBandCapsRef
import Uniform2752InteriorBandErase

/-! At depth two the residue map on the 512 depth-nine cells
is injective. Its single demand term pays the long gap budget. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (capsOf)
set_option autoImplicit false
set_option maxRecDepth 8000

theorem resid_two (S : Finset Arc) : (resid 2 (gaps S)).card = (missing S).card * 4 * 4 := by
  have eq : (gaps S).card = (missing S).card * 4 := depth_nine S
  rw [resid,card_image_of_injOn,card_product,eq,card_range]
  · rfl
  have bounded : ∀ a ∈ gaps S, 0 ≤ a ∧ a < 512 := fun a h => mem_Ico.mp (mem_filter.mp h).1
  generalize gaps S = G at bounded ⊢
  rintro ⟨a,i⟩ h ⟨b,j⟩ k e
  obtain ⟨ha,hi⟩ := mem_product.mp h
  obtain ⟨hb,hj⟩ := mem_product.mp k
  have za : 0 ≤ a ∧ a < 512 := bounded _ ha
  have zb : 0 ≤ b ∧ b < 512 := bounded _ hb
  have ii : i < 4 := mem_range.mp hi
  have jj : j < 4 := mem_range.mp hj
  change (4*a+i)%2049 = (4*b+j)%2049 at e
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at e
  exact Prod.ext (by omega) (by omega)

theorem long_need (S : Finset Arc) {q : ℕ} (hq : q ≤ 28) (K : ℕ → ℕ) :
    4*(missing S).card - (capsOf q K).getD 0 0 / 4 - 4 * Small.eta (gaps S) ≤
      demand K q (fun h => (resid h (gaps S)).card) - 4 * Small.eta (gaps S) := by
  have c : cap K q 2 ≤ (capsOf q K).getD 0 0 := cap_le hq K (by decide)
  have d : ((resid 2 (gaps S)).card - cap K q 2 + (4-1)) / 4 ≤
      demand K q (fun h => (resid h (gaps S)).card) :=
    le_sup (f := fun h => ((resid h (gaps S)).card - cap K q h + (2^h-1))/2^h)
      (mem_Icc.mpr (by decide : 2 ≤ (2:ℕ) ∧ 2 ≤ (6:ℕ)))
  rw [resid_two] at d
  omega

#print axioms long_need
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
