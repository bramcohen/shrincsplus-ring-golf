import Uniform2752InteriorBandIntervalRef
import Uniform2752InteriorBandBlockCell
import Uniform2752InteriorBandPopcBits
import Uniform2752InteriorBandSieve

/-! Each set bit gives a distinct member of the physical residue
set. This direction suffices for a lower bound on demand. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000

theorem bit_mem {S : Finset Arc} (valid : Profile.Valid S) (h i : ℕ)
    (bit : (imageMask h (intervals 0 (encoded S)) 0).testBit i = true) :
    (i : ℤ) ∈ resid h (gaps S) := by
  rcases mask_member h (intervals 0 (encoded S)) 0 i bit with bad|⟨iv,mem,b⟩
  · simp at bad
  obtain ⟨z,t,lo,hi,ht,e⟩ := block_cell (l := iv.1) (u := iv.2) (h := h) (i := i) b
  have miss := mem_sdiff.mp (uncovered valid mem lo hi)
  have small := mem_range.mp miss.1
  have gap : (z : ℤ) ∈ gaps S := by
    refine mem_filter.mpr ⟨mem_Ico.mpr (by omega),?_⟩
    rw [Int.toNat_natCast]
    exact miss.2
  refine mem_image.mpr ⟨((z : ℤ),t),mem_product.mpr ⟨gap,mem_range.mpr ht⟩,?_⟩
  change ((2:ℤ)^h * z + t) % 2049 = _
  exact_mod_cast e

theorem popc_bound {S : Finset Arc} (valid : Profile.Valid S) (h : ℕ) :
    popc (RES+1) (imageMask h (intervals 0 (encoded S)) 0) ≤
      (resid h (gaps S)).card := by
  rw [popc_eq]
  refine card_le_card_of_injOn (fun i : ℕ => (i : ℤ)) ?_ (fun _ _ _ _ e => Int.ofNat_injective e)
  intro i hi
  apply bit_mem valid h i
  exact (mem_filter.mp hi).2

theorem images_bound {S : Finset Arc} (valid : Profile.Valid S) {k : ℕ} (hk : k < 5) :
    (images (intervals 0 (encoded S))).getD k 0 ≤ (resid (k+2) (gaps S)).card := by
  rw [images,List.getD,List.getElem?_eq_getElem (by simpa using hk),Option.getD_some,
    List.getElem_map,List.getElem_range]
  exact popc_bound valid _

#print axioms images_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
