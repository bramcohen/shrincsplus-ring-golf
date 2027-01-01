import Uniform2752LargeFirstReadWrappedMask
import Uniform2752LargeFirstReadGapInterval

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

theorem mask_exact {S : Finset Arc} (valid : Profile.Valid S) (h : ℕ) :
    let m := imageMask h (intervals 0 (encoded S)) 0
    ((range (RES+1)).filter (fun i => m.testBit i = true)).image (fun i : ℕ => (i : ℤ)) =
      resid h (gaps S) := by
  intro m
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact bit_mem valid _ _ (mem_filter.mp hi).2
  intro hx
  obtain ⟨⟨z,t⟩,mem,rfl⟩ := mem_image.mp hx
  obtain ⟨hz,ht⟩ := mem_product.mp mem
  have nonneg : 0 ≤ z := (mem_Ico.mp (mem_filter.mp hz).1).1
  let i := (2^h*z.toNat+t)%2049
  have lt : i < RES := Nat.mod_lt _ (by decide)
  have hit : m.testBit i = true := mask_cell (mem_range.mp ht) (gap_covered valid hz)
  refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega : i < RES+1),hit⟩,?_⟩
  change (i : ℤ) = (2^h*z+(t : ℤ))%2049
  simp [i,Int.toNat_of_nonneg nonneg]

theorem images_exact {S : Finset Arc} (valid : Profile.Valid S) {k : ℕ} (hk : k < 5) :
    (images (intervals 0 (encoded S))).getD k 0 = (resid (k+2) (gaps S)).card := by
  rw [images,List.getD,List.getElem?_eq_getElem (by simpa using hk),Option.getD_some,
    List.getElem_map,List.getElem_range,popc_eq]
  have eq := mask_exact valid (k+2)
  dsimp only at eq
  rw [← eq]
  symm
  apply card_image_of_injective
  exact Int.ofNat_injective

#print axioms images_exact
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
