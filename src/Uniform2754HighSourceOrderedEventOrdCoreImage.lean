import Uniform2754HighSourceOrderedEventCore

/-! Relabel sites at each date by an injection commuting with the
neighbor map and with both child maps. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable (f : ℕ → Site → Site) (hi : ∀ t, Function.Injective (f t))
  (hs : ∀ t x, f t (sh x) = sh (f t x))
  (hk : ∀ t x b, f (t+1) (step x b) = step (f t x) b)

include hk in
theorem kids_image (t : ℕ) (T : Finset Site) :
    kids (T.image (f t)) = (kids T).image (f (t+1)) := by
  ext c
  rw [mem_kids,mem_image]
  constructor
  · rintro ⟨x,hx,b,rfl⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact ⟨step y b,(mem_kids _ _).mpr ⟨y,hy,b,rfl⟩,hk t y b⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,hy,b,rfl⟩ := (mem_kids _ _).mp hx
    exact ⟨f t y,mem_image_of_mem _ hy,b,(hk t y b).symm⟩

include hi hs in
theorem pairs_image (t : ℕ) (T : Finset Site) :
    pairsOf (T.image (f t)) = pairsOf T := by
  unfold pairsOf
  rw [filter_image,card_image_of_injective _ (hi t)]
  simp [← hs,mem_image,(hi t).eq_iff]

include hi hs hk

theorem coreOK_image (t : ℕ) (R T U : Finset Site) :
    coreOK (R.image (f t)) (T.image (f t)) (U.image (f (t+1))) ↔ coreOK R T U := by
  simp only [coreOK,inEv,← image_union,forall_mem_image,exists_mem_image,
    ← hs,← hk,(hi t).eq_iff,(hi (t+1)).eq_iff]
  simp [mem_image,(hi t).eq_iff]

theorem core_image (q : ℚ) (r F : ℕ → ℚ) (R : ℕ → Finset Site)
    (a b : ℕ → ℚ) (n t : ℕ) (T : Finset Site) :
    GC q r F (fun i => (R i).image (f i)) a b n t (T.image (f t)) =
      GC q r F R a b n t T := by
  induction n generalizing t T with
  | zero =>
    simp only [GC,image_subset_image_iff (hi t),← image_inter _ _ (hi t),
      card_image_of_injective _ (hi t)]
  | succ n ih =>
    rw [GC,GC,← image_inter _ _ (hi t),card_image_of_injective _ (hi t),
      ← image_union,pairs_image f hi hs,kids_image f hk,powerset_image,
      sum_image (image_injective (hi (t+1))).injOn]
    congr 2
    refine sum_congr rfl fun U _ => ?_
    simp only [coreOK_image f hi hs hk,card_image_of_injective _ (hi (t+1)),ih]

#print axioms core_image
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
