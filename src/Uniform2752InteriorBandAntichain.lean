import Uniform2752InteriorBandClassCapacity
import Uniform2752InteriorBandAvailable

/-! Prescribed-site extension count for the actual later marker
intervals, with the tariff's exact class sizes. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
open Finset Uniform2752InteriorBandTariff Columns.Fanout Grid
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X : Type} {k : X → Key} {S J : Finset X}
  {F : Finset (Finset X)} {K : Counts}

def antichain (k : X → Key) (m : Finset X) : Prop :=
  ∀ x ∈ m, ∀ y ∈ m, kind (k y) < kind (k x) → ¬ Grid.segment (k y) ⊆ Grid.segment (k x)

def capacity (r i : Kind) := available (width i) (width r)

theorem allowed_spec {f : X → Kind} {rel : X → X → Prop} {x y : X} {i : Kind}
    (h : y ∈ allowed f S rel x i) : y ∈ S ∧ f y = i ∧ rel x y := by
  obtain ⟨mem,ok⟩ := mem_filter.mp h
  exact ⟨(mem_filter.mp mem).1,(mem_filter.mp mem).2,ok⟩

theorem antichain_bound (validAt : ∀ x ∈ S, Grid.valid (k x)) (inj : Set.InjOn k S)
    (legal : ∀ m ∈ F, J ⊆ m ∧ counts (kind ∘ k) m = K)
    (pool : ∀ m ∈ F, m ⊆ S) (anti : ∀ m ∈ F, antichain k m)
    (r : Kind) (peak : 0 < K r) (endAt : ∀ i, r < i → K i = 0) :
    F.card ≤ ∏ i, choices (capacity r) K (counts (kind ∘ k) J) i := by
  let rel := fun x y => ¬ Grid.segment (k y) ⊆ Grid.segment (k x)
  have sub (i : Kind) : part (kind ∘ k) S i ⊆ S := filter_subset _ _
  refine extension_bound _ r rel legal pool (fun m hm => anti m hm) peak endAt ?_ ?_
  · exact Grid.full (fun x hx => validAt x (sub _ hx)) (inj.mono (sub _)) r
      (fun x hx => (mem_filter.mp hx).2)
  intro x hx i lt
  have eq : kind (k x) = r := (mem_filter.mp hx).2
  have less : i < kind (k x) := eq.symm ▸ lt
  have cut : allowed (kind ∘ k) S rel x i ⊆ S := fun _ hy => (allowed_spec hy).1
  rw [capacity,← eq]
  exact Grid.smaller (fun y hy => validAt y (cut hy)) (inj.mono cut)
    (validAt x (sub r hx)) less (fun y hy => (allowed_spec hy).2.1)
    (fun y hy => (allowed_spec hy).2.2)

#print axioms antichain_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
