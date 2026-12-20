import Uniform2754HighSourceOrderedEventOrdPinRunDay

/-! A certificate can upper-bound each nonempty run once and then
propagate the prices by strict descent in the number of pins. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.RunCover
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {α : Type} [DecidableEq α]
open RunChain
variable {R : ℕ → Slice} {b : ℕ → ℚ} {r : Pin → ℝ}
  {J : Finset ℕ} {D : Finset Pin} {k : ℕ}

theorem total_le (hb : ∀ t, 0 ≤ b t) (hr : ∀ p, 0 ≤ r p)
    (date : ∀ p ∈ D, p.1 ∈ J) (goal : Finset Pin → ℝ)
    (h0 : total R b r J ∅ ≤ goal ∅)
    (hs : ∀ U ⊆ D, U.card ≤ k → ∀ t x, (t,x) ∈ U →
      (∑ A ∈ (slice U t).powerset with x ∈ A,
        run R b r t A * goal (U \ lift t A)) ≤ goal U) :
    ∀ U ⊆ D, U.card ≤ k → total R b r J U ≤ goal U := by
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hu hk
    by_cases he : U = ∅
    · rw [he]
      exact h0
    obtain ⟨⟨t,x⟩,hx⟩ := nonempty_iff_ne_empty.mpr he
    refine (total_step R b r hb hr (date _ (hu hx)) hx).trans
      (le_trans ?_ (hs U hu hk t x hx))
    refine sum_le_sum fun A hA => mul_le_mul_of_nonneg_left ?_ ?_
    · have hm : (t,x) ∈ lift t A := mem_image.mpr ⟨x,(mem_filter.mp hA).2,rfl⟩
      have hsub : U \ lift t A ⊂ U :=
        ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 hm⟩
      exact ih _ hsub (sdiff_subset.trans hu) ((card_le_card sdiff_subset).trans hk)
    · unfold run singleRun
      refine sum_nonneg fun _ _ => price_nonneg ?_ (fun i => hr (t,i))
      intro i
      exact_mod_cast add_nonneg zero_le_one (hb t)

#print axioms total_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.RunCover
