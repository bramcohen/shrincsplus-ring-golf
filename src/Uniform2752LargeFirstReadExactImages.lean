import Uniform2752InteriorBandImageBound
import Uniform2752LargeFirstReadWrappedMask

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

theorem gap_interval (xs : List Arc) (v n : ℕ) (loV : v ≤ n) (hiN : n < 128)
    (valid : ∀ x ∈ xs, x ∈ arcs) (outside : ∀ x ∈ xs, n ∉ cells x) :
    ∃ iv ∈ intervals v (xs.map index), iv.1 ≤ n ∧ n < iv.2 := by
  induction xs generalizing v with
  | nil =>
    have lt : v < Uniform2752InteriorBandSieveRef.width := loV.trans_lt hiN
    rw [List.map_nil,intervals,if_pos lt]
    exact ⟨_,List.mem_singleton_self _,loV,hiN⟩
  | cons x xs ih =>
    have good := valid x (by simp)
    simp only [List.map_cons,intervals,Uniform2752InteriorBandSieveRef.lo,
      Uniform2752InteriorBandSieveRef.hi,at_index good,record]
    by_cases left : n < lo x
    · refine ⟨(v,lo x),List.mem_append_left _ ?_,loV,left⟩
      rw [if_pos (loV.trans_lt left)]
      exact List.mem_singleton_self _
    have next : hi x ≤ n := by
      by_contra! no
      exact outside x (by simp) (mem_Ico.mpr ⟨le_of_not_gt left,no⟩)
    obtain ⟨iv,mem,low,high⟩ := ih _ next (fun y hy => valid y (List.mem_cons_of_mem _ hy))
      (fun y hy => outside y (List.mem_cons_of_mem _ hy))
    exact ⟨iv,List.mem_append_right _ mem,low,high⟩

theorem gap_covered {S : Finset Arc} (valid : Profile.Valid S) {z : ℤ} (hz : z ∈ gaps S) :
    ∃ iv ∈ intervals 0 (encoded S), iv.1 ≤ z.toNat/4 ∧ z.toNat/4 < iv.2 := by
  have en := valid.1.enumerated valid.2.1 valid.2.2
  obtain ⟨h,no⟩ := mem_filter.mp hz
  have bound := mem_Ico.mp h
  exact gap_interval _ _ _ (Nat.zero_le _) (by omega) en.valid
    fun x hx mem => no (mem_biUnion.mpr ⟨x,mem_ordered.mp hx,mem⟩)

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

end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
