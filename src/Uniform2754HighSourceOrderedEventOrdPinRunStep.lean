import Uniform2754HighSourceOrderedEventOrdPinRunPrice

/-! Every completion has a run containing the selected forced pin.
Dropping separation between that run and the rest gives a recurrence
on strictly fewer forced pins. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.RunCover
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {α : Type} [DecidableEq α]
variable {D : Finset α} {d : α → α} {b r : α → ℝ} {U : Finset α}

theorem cost_step (hb : ∀ i, 0 ≤ b i) (hr : ∀ i, 0 ≤ r i)
    {p : α} (hp : p ∈ U) :
    cost D d b r U ≤
      ∑ A ∈ U.powerset with p ∈ A, singleRun D d b r A * cost D d b r (U \ A) := by
  let J := U.powerset.filter (fun A => p ∈ A)
  let K := J.sigma fun A => runs D d A ×ˢ options D d (U \ A)
  let V := fun S : Finset α => if h : p ∈ S then Classical.choose (find_run d h) else ∅
  have hi (S : Finset α) (hs : S ∈ options D d U) :
      V S ⊆ S ∧ p ∈ V S ∧ linked d S (V S) ∧ whole d (V S) := by
    have h := (mem_filter.mp hs).2.1 hp
    simpa only [V,dif_pos h] using Classical.choose_spec (find_run d h)
  let j : Finset α → (Σ _ : Finset α, Finset α × Finset α) :=
    fun S => ⟨U ∩ V S,V S,S \ V S⟩
  let F : (Σ _ : Finset α, Finset α × Finset α) → ℝ :=
    fun z => price d b r z.1 z.2.1 * price d b r (U \ z.1) z.2.2
  have sub : (options D d U).image j ⊆ K := by
    intro z hz
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hz
    obtain ⟨hv,hp',hl,hw⟩ := hi S hs
    obtain ⟨hd,hu,ha⟩ := mem_filter.mp hs
    have hsD := mem_powerset.mp hd
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left,
      mem_inter.mpr ⟨hp,hp'⟩⟩,mem_product.mpr ⟨?_,?_⟩⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (hv.trans hsD),
        inter_subset_right,hl.restrict ha hv⟩,hw⟩
    · refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans hsD),?_,
        hl.diff.restrict ha sdiff_subset⟩
      intro i h
      obtain ⟨h1,h2⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨hu h1,fun h3 => h2 (mem_inter.mpr ⟨h1,h3⟩)⟩
  have inj : Set.InjOn j (options D d U) := by
    intro S hs T ht e
    have eq := congrArg (fun z : (Σ _ : Finset α, Finset α × Finset α) =>
      z.2.2 ∪ z.2.1) e
    simpa only [j,sdiff_union_of_subset (hi S hs).1,sdiff_union_of_subset (hi T ht).1] using eq
  calc
    _ = ∑ z ∈ (options D d U).image j, F z := by
      rw [sum_image inj]
      exact sum_congr rfl fun S hs => price_split b r U (hi S hs).2.2.1 (hi S hs).1
    _ ≤ ∑ z ∈ K, F z := sum_le_sum_of_subset_of_nonneg sub fun z _ _ =>
      mul_nonneg (price_nonneg hb hr) (price_nonneg hb hr)
    _ = _ := by
      unfold K J
      rw [sum_sigma]
      refine sum_congr rfl fun A _ => ?_
      rw [sum_product]
      unfold singleRun cost
      simp only [F,sum_mul,mul_sum]
      exact sum_comm

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.RunCover
