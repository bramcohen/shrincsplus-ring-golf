import Uniform2752InteriorBandAntichain

/-! Keep maximal occupied intervals. Each covered cell belongs to
a retained interval, even when maximal intervals overlap. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
open Finset Columns.Fanout Grid
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X : Type} (k : X → Key)

def thin (S : Finset X) :=
  S.filter fun y => ∀ x ∈ S, kind (k y) < kind (k x) → ¬ segment (k y) ⊆ segment (k x)

theorem thin_sub (S : Finset X) : thin k S ⊆ S := filter_subset _ _

theorem thin_anti (S : Finset X) : antichain k (thin k S) := by
  intro x hx y hy
  exact (mem_filter.mp hy).2 x (thin_sub k S hx)

theorem thin_cover (S : Finset X) :
    (thin k S).biUnion (segment ∘ k) = S.biUnion (segment ∘ k) := by
  ext a
  simp only [mem_biUnion,Function.comp_apply]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x,thin_sub k S hx,h⟩
  rintro ⟨x,hx,h⟩
  obtain ⟨y,hy,high⟩ := exists_max_image (S.filter fun z => a ∈ segment (k z))
    (kind ∘ k) ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
  obtain ⟨ys,ay⟩ := mem_filter.mp hy
  exact ⟨y,mem_filter.mpr ⟨ys,fun z hz lt sub =>
    (not_le.mpr lt) (high z (mem_filter.mpr ⟨hz,sub ay⟩))⟩,ay⟩

def weight (x : X) := width (kind (k x))

theorem thin_weight (S : Finset X) {c : ℕ}
    (h : c ≤ (S.biUnion (segment ∘ k)).card) :
    c ≤ ∑ x ∈ thin k S, weight k x := by
  rw [← thin_cover] at h
  refine h.trans (card_biUnion_le.trans ?_)
  exact sum_le_sum fun x _ => by simp [weight,Grid.segment,cells]

#print axioms thin_anti
#print axioms thin_weight
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
