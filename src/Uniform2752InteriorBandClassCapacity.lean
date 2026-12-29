import Uniform2752InteriorBandIntervalKey

/-! Transfer interval counts to an arbitrary set of requests with
distinct ordinary marker coordinates. Omitted endpoints are allowed. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Grid
open Finset Uniform2752InteriorBandTariff Columns.Fanout
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X : Type} {k : X → Key} {S : Finset X}

def segment (p : Key) := cells (kind p) (index p)

theorem class_size (validAt : ∀ x ∈ S, valid (k x)) (inj : Set.InjOn k S)
    (i : Fin 8) (B : Finset ℕ) (tags : ∀ x ∈ S, kind (k x) = i ∧ index (k x) ∈ B) :
    S.card ≤ B.card := by
  have one : Set.InjOn (fun x => index (k x)) S := by
    intro x hx y hy eq
    exact inj hx hy (unique (validAt x hx) (validAt y hy)
      ((tags x hx).1.trans (tags y hy).1.symm) eq)
  rw [← card_image_of_injOn one]
  exact card_le_card (image_subset_iff.mpr fun x hx => (tags x hx).2)

theorem full (validAt : ∀ x ∈ S, valid (k x)) (inj : Set.InjOn k S)
    (r : Fin 8) (tags : ∀ x ∈ S, kind (k x) = r) :
    S.card ≤ available (width r) (width r) := by
  rw [available,if_pos (Or.inl rfl),← card_range (W (width r))]
  refine class_size validAt inj r _ (fun x hx => ⟨tags x hx,mem_range.mpr ?_⟩)
  rw [← tags x hx]
  exact (coordinates _ _ (validAt x hx)).1

theorem smaller (validAt : ∀ x ∈ S, valid (k x)) (inj : Set.InjOn k S)
    {p : Key} (hp : valid p) {i : Fin 8} (lt : i < kind p)
    (tags : ∀ x ∈ S, kind (k x) = i)
    (anti : ∀ x ∈ S, ¬ segment (k x) ⊆ segment p) :
    S.card ≤ available (width i) (width (kind p)) := by
  refine le_trans (class_size validAt inj i _ ?_) (capacity lt (size hp))
  intro x hx
  refine ⟨tags x hx,mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩⟩
  · rw [← tags x hx]
    exact (coordinates _ _ (validAt x hx)).1
  rw [← tags x hx]
  exact anti x hx

#print axioms smaller
#print axioms full
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Grid
