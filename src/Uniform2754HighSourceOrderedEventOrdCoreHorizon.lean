import Uniform2754HighSourceOrderedEventCore

/-! Padding with empty slices and adding allowed roots only increase
the core sum. Thus one full-horizon check covers shorter horizons. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {q : ℚ} {r F a b : ℕ → ℚ} {R S : ℕ → Finset Site}
  (hr : RatesOK q r F) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)

private theorem core_mono {X Y T U : Finset Site} (h : X ⊆ Y)
    (hc : coreOK X T U) : coreOK Y T U := by
  intro x hx
  rcases hc x hx with (h1|h2|⟨y,hy,he⟩)|hu
  · exact Or.inl (Or.inl (h h1))
  · exact Or.inl (Or.inr (Or.inl (union_subset_union Subset.rfl h h2)))
  · exact Or.inl (Or.inr (Or.inr ⟨y,union_subset_union Subset.rfl h hy,he⟩))
  · exact Or.inr hu

include hr ha hb
private theorem extend_step (R : ℕ → Finset Site) (n t : ℕ) (T : Finset Site)
    (ht : T ⊆ R t) (hn : 1 ≤ GC q r F R a b n (t+1) ∅) :
    (1 + a t) ^ (T ∩ R t).card ≤ GC q r F R a b (n+1) t T := by
  rw [GC]
  apply le_mul_of_one_le_right (pow_nonneg (add_nonneg zero_le_one (ha t)) _)
  refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (hb t))) ?_
  apply le_trans _ (single_le_sum (f := fun U : Finset Site =>
    if coreOK (R t) T U then (F (t+1) / (q*r t + F (t+1))) ^ U.card *
      GC q r F R a b n (t+1) U else 0) ?_ (empty_mem_powerset _))
  · have hc : coreOK (R t) T ∅ := fun _ hx => Or.inl (Or.inl (ht hx))
    simpa only [if_pos hc,card_empty,pow_zero,one_mul] using hn
  · intro U _
    split
    · exact mul_nonneg (pow_nonneg (hr.hpp t) _) (GC_nonneg hr R ha hb _ _ _)
    · exact le_rfl

theorem empty_core (R : ℕ → Finset Site) (n t : ℕ) :
    1 ≤ GC q r F R a b n t ∅ := by
  induction n generalizing t with
  | zero => simp [GC]
  | succ n ih =>
    simpa using extend_step hr ha hb R n t ∅ (empty_subset _) (ih (t+1))

theorem core_horizon (hR : ∀ t, R t ⊆ S t) {n m : ℕ} (h : n ≤ m)
    (t : ℕ) (T : Finset Site) :
    GC q r F R a b n t T ≤ GC q r F S a b m t T := by
  induction n generalizing m t T with
  | zero =>
    rw [GC]
    split
    · rename_i ht
      have hh := ht.trans (hR t)
      have hpow := pow_le_pow_right₀ (le_add_of_nonneg_right (a := (1:ℚ)) (ha t))
        (card_le_card (inter_subset_inter (Subset.rfl : T ⊆ T) (hR t)))
      cases m with
      | zero => rwa [GC,if_pos hh]
      | succ m => exact hpow.trans (extend_step hr ha hb S m t T hh (empty_core hr ha hb _ _ _))
    · exact GC_nonneg hr S ha hb _ _ _
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hu : T ∪ R t ⊆ T ∪ S t := union_subset_union Subset.rfl (hR t)
      have hk : kids (T ∪ R t) ⊆ kids (T ∪ S t) := by
        intro c hc
        obtain ⟨x,hx,v,rfl⟩ := (mem_kids _ _).mp hc
        exact (mem_kids _ _).mpr ⟨x,hu hx,v,rfl⟩
      have hp : pairsOf (T ∪ R t) ≤ pairsOf (T ∪ S t) := by
        apply card_le_card
        intro x hx
        obtain ⟨hx,hy⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hu hx,hu hy⟩
      rw [GC,GC]
      refine mul_le_mul (pow_le_pow_right₀ (le_add_of_nonneg_right (ha t))
        (card_le_card (inter_subset_inter Subset.rfl (hR t)))) ?_ ?_
        (pow_nonneg (add_nonneg zero_le_one (ha t)) _)
      · refine mul_le_mul (pow_le_pow_right₀ (le_add_of_nonneg_right (hb t)) hp) ?_ ?_
          (pow_nonneg (add_nonneg zero_le_one (hb t)) _)
        · refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
            (powerset_mono.mpr hk) ?_)
          · intro U _
            split
            · rename_i hc
              rw [if_pos (core_mono (hR t) hc)]
              exact mul_le_mul_of_nonneg_left (ih (by omega) _ _) (pow_nonneg (hr.hpp t) _)
            · split
              · exact mul_nonneg (pow_nonneg (hr.hpp t) _) (GC_nonneg hr S ha hb _ _ _)
              · exact le_rfl
          · intro U _ _
            split
            · exact mul_nonneg (pow_nonneg (hr.hpp t) _) (GC_nonneg hr S ha hb _ _ _)
            · exact le_rfl
        · apply sum_nonneg
          intro U _
          split
          · exact mul_nonneg (pow_nonneg (hr.hpp t) _) (GC_nonneg hr R ha hb _ _ _)
          · exact le_rfl
      · apply mul_nonneg (pow_nonneg (add_nonneg zero_le_one (hb t)) _)
        apply sum_nonneg
        intro U _
        split
        · exact mul_nonneg (pow_nonneg (hr.hpp t) _) (GC_nonneg hr R ha hb _ _ _)
        · exact le_rfl

#print axioms core_horizon
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
