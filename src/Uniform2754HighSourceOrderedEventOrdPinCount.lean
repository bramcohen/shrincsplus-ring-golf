import Uniform2754HighSourceOrderedEventOrdPinSize

/-! Each extension by an unordered pair appears once for every
choice of the two new labels inside the enlarged set. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {α : Type} [DecidableEq α] (D : Finset α) (f : Finset α → ℝ)

theorem sum_extensions {k : ℕ} {U : Finset α} (hu : U ∈ D.powersetCard k) :
    ∑ V ∈ (D \ U).powersetCard 2, f (U ∪ V) =
      ∑ W ∈ (D.powersetCard (k+2)).filter (fun W => U ⊆ W), f W := by
  obtain ⟨hs,hk⟩ := mem_powersetCard.mp hu
  refine sum_bij (fun V _ => U ∪ V) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro V hv
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hv
    have hd : Disjoint U V := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hsub h')).2 h
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset hs (hsub.trans sdiff_subset),by rw [card_union_of_disjoint hd,hk,hcard]⟩,
      subset_union_left⟩
  · intro V hv W hw he
    have aux (S : Finset α) (h : S ∈ (D \ U).powersetCard 2) : (U ∪ S) \ U = S := by
      have hh := (mem_powersetCard.mp h).1
      ext x
      simp only [mem_sdiff,mem_union]
      exact ⟨fun hx => hx.1.resolve_left hx.2,fun hx => ⟨Or.inr hx,(mem_sdiff.mp (hh hx)).2⟩⟩
    exact (aux V hv).symm.trans ((congrArg (fun X => X \ U) he).trans (aux W hw))
  · intro W hw
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    obtain ⟨hs',hk'⟩ := mem_powersetCard.mp hw
    refine ⟨W \ U,mem_powersetCard.mpr ⟨?_,?_⟩,union_sdiff_of_subset hw'⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨hs' (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    · rw [card_sdiff_of_subset hw',hk',hk]
      omega

theorem count_pairs (k : ℕ) :
    (∑ U ∈ D.powersetCard k, ∑ V ∈ (D \ U).powersetCard 2, f (U ∪ V)) =
      (Nat.choose (k + 2) 2 : ℝ) * layerMass D f (k + 2) := by
  calc
    _ = ∑ U ∈ D.powersetCard k, ∑ W ∈ D.powersetCard (k + 2),
        if U ⊆ W then f W else 0 := by
      refine sum_congr rfl fun U hu => ?_
      rw [sum_extensions D f hu,sum_filter]
    _ = _ := by
      rw [sum_comm,layerMass,mul_sum]
      refine sum_congr rfl fun W hw => ?_
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hw
      have hh : (D.powersetCard k).filter (fun U => U ⊆ W) = W.powersetCard k := by
        ext U
        simp only [mem_filter,mem_powersetCard]
        exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans hs,h.2⟩,h.1⟩⟩
      rw [← sum_filter,hh,sum_const,card_powersetCard,hc,nsmul_eq_mul,
        ← Nat.choose_symm (show 2 ≤ k+2 by omega),Nat.add_sub_cancel]

theorem addTwo_iff (σ : ℝ) : AddTwoPins D f σ ↔ TwoStep D f σ := by
  unfold AddTwoPins TwoStep
  simp only [count_pairs,mul_assoc]
  refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ => ?_
  exact mul_le_mul_iff_right₀ (by exact_mod_cast Nat.choose_pos (show 2 ≤ k+2 by omega))

#print axioms addTwo_iff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
