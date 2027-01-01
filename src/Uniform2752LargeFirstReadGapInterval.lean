import Uniform2752InteriorBandImageBound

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

#print axioms gap_covered
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
