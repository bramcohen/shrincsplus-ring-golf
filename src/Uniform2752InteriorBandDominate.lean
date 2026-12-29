import Uniform2752InteriorBandRowEval

/-! A discarded row has a retained replacement of at least its
value, including after subsequent insertions. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Lanes
open Uniform2752InteriorBandTariff
open Uniform2752InteriorBandPrice (prodAt)
set_option autoImplicit false

theorem coeff_le {v w : Row} (nd : Clean w) (h : covers v w = true) (k : Label) :
    rget w k ≤ rget v k := by
  by_cases hk : k ∈ w.map Prod.fst
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
    rw [lookup nd hp]
    exact of_decide_eq_true (List.all_eq_true.mp h _ hp)
  rw [absent hk]
  exact Nat.zero_le _

theorem covers_le (x : List ℕ) {v w : Row} (nv : Clean v) (nw : Clean w)
    (h : covers v w = true) : evaluate x w ≤ evaluate x v := by
  let ks := (v.map Prod.fst ++ w.map Prod.fst).dedup
  have hv : ∀ k ∈ v.map Prod.fst, k ∈ ks := by intro k hk; simp [ks,hk]
  have hw : ∀ k ∈ w.map Prod.fst, k ∈ ks := by intro k hk; simp [ks,hk]
  have u : ks.Nodup := List.nodup_dedup _
  rw [← eq_value x w ks nw u hw,← eq_value x v ks nv u hv]
  unfold value
  clear hv hw u
  induction ks with
  | nil => exact le_rfl
  | cons k ks ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (coeff_le nw h k)) ih

theorem clean_keep (rs : List Row) (r : Row)
    (all : ∀ t ∈ rs, Clean t) (nd : Clean r) : ∀ t ∈ keep rs r, Clean t := by
  unfold keep
  split
  · exact all
  intro t ht
  rw [List.mem_append,List.mem_singleton] at ht
  rcases ht with mem|rfl
  · exact all t (List.mem_filter.mp mem).1
  exact nd

theorem retained (x : List ℕ) (rs : List Row) (r : Row)
    (all : ∀ t ∈ rs, Clean t) (nd : Clean r) {t : Row} (ht : t ∈ r :: rs) :
    ∃ v ∈ keep rs r, evaluate x t ≤ evaluate x v := by
  unfold keep
  split
  · rename_i some
    obtain ⟨v,hv,dom⟩ := List.any_eq_true.mp some
    rcases List.mem_cons.mp ht with rfl|mem
    · exact ⟨v,hv,covers_le x (all v hv) nd dom⟩
    exact ⟨t,mem,le_rfl⟩
  rcases List.mem_cons.mp ht with rfl|mem
  · exact ⟨_,List.mem_append.mpr (Or.inr List.mem_cons_self),le_rfl⟩
  by_cases h : covers r t = true
  · exact ⟨r,List.mem_append.mpr (Or.inr List.mem_cons_self),covers_le x nd (all _ mem) h⟩
  exact ⟨t,List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨mem,by simp [h]⟩)),le_rfl⟩

#print axioms retained
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Lanes
