import Uniform2752InteriorBandGroup

/-! Collect the ordinary marker price by weight counts. Only
vectors extending all prescribed counts contribute. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
open Finset Columns.Fanout
open scoped Classical
noncomputable section
set_option autoImplicit false

def total (T : Finset Counts) (r : Counts → Kind) (C : Counts → ℚ)
    (p : Kind → ℚ) (j : Counts) :=
  ∑ K ∈ T.filter (fun K => j ≤ K), (ways (r K) K j : ℚ) * (C K * units p K)

theorem sum_bound {X : Type} {k : X → Key} {S : Finset X}
    (validAt : ∀ x ∈ S, Grid.valid (k x)) (inj : Set.InjOn k S)
    {F : Finset (Finset X)} (pool : ∀ m ∈ F, m ⊆ S) (anti : ∀ m ∈ F, antichain k m)
    (T : Finset Counts) (r : Counts → Kind) (high : ∀ K ∈ T, top (r K) K)
    (covers : ∀ m ∈ F, shape k m ∈ T)
    (P : X → ℚ) (p : Kind → ℚ) (p0 : ∀ i, 0 ≤ p i)
    (pay : ∀ x ∈ S, 0 ≤ P x ∧ P x ≤ p (kind (k x)))
    (coeff : Finset X → ℚ) (C : Counts → ℚ) (c0 : ∀ K ∈ T, 0 ≤ C K)
    (cap : ∀ m ∈ F, coeff m ≤ C (shape k m)) (J : Finset X) :
    ∑ m ∈ F.filter (fun m => J ⊆ m), coeff m * (∏ x ∈ m, P x) ≤
      total T r C p (shape k J) := by
  have into : ∀ m ∈ F.filter (fun m => J ⊆ m),
      shape k m ∈ T.filter (fun K => shape k J ≤ K) := by
    intro m hm
    obtain ⟨hf,hj⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨covers m hf, fun i => card_le_card (part_mono (kind ∘ k) hj i)⟩
  rw [← sum_fiberwise_of_maps_to into]
  refine sum_le_sum fun K hk => ?_
  have hT := (mem_filter.mp hk).1
  refine group_bound validAt inj (fun m hm =>
    ⟨(mem_filter.mp (mem_filter.mp hm).1).2,(mem_filter.mp hm).2⟩)
    (fun m hm => pool m (mem_filter.mp (mem_filter.mp hm).1).1)
    (fun m hm => anti m (mem_filter.mp (mem_filter.mp hm).1).1)
    _ (high K hT) P p p0 pay coeff _ (c0 K hT) ?_
  intro m hm
  obtain ⟨hf,eq⟩ := mem_filter.mp hm
  rw [← eq]
  exact cap m (mem_filter.mp hf).1

#print axioms sum_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
