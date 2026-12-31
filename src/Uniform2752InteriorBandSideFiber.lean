import Uniform2752InteriorBandGroupAdvance

/-! Recover the grouped cost from uncompressed successor counts.
The factor for the entering count is already in the denominator
of the normalized row weights. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Finset Uniform2752InteriorBandValue Uniform2752InteriorBandTargets Boundary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

variable {X : Type} [Fintype X] {p : Inputs} {b : ℕ} {B : BlockIn} {fi : FlagIn}

def rawSide (a : ℕ → X → Address) (b : ℕ) (side : X → Bool) (w : X → ℚ)
    (mark : X → Prop) (h : ℕ) (m t : Bool) :=
  ∑ x with (a (b+1) x).count = h ∧ decide (mark x) = m ∧ side x = t, w x

def fiberCost (b j : ℕ) (S : Finset ℕ) (cost : ℕ → ℚ) :=
  ∑ h ∈ S with index (b+1) h = j, cost h * scale (b+1) h

theorem side_fiber (a : ℕ → X → Address) (b : ℕ) (side : X → Bool) (w : X → ℚ)
    (mark : X → Prop) (j : ℕ) (m t : Bool) (S : Finset ℕ)
    (mem : ∀ x, (a (b+1) x).count ∈ S) :
    sideCost a b side w mark j m t =
      fiberCost b j S (fun h => rawSide a b side w mark h m t) := by
  unfold sideCost fiberCost
  rw [← sum_fiberwise_of_maps_to
    (t := S.filter (fun h => index (b+1) h = j))
    (fun x hx => mem_filter.mpr ⟨mem x,(mem_filter.mp hx).2.1⟩)]
  refine sum_congr rfl fun h hh => ?_
  simp only [rawSide,sum_mul]
  refine sum_congr ?_ fun x hx => ?_
  · apply Finset.ext
    intro x
    have e := (mem_filter.mp hh).2
    constructor
    · intro hx
      obtain ⟨hx,eq⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_univ _,eq,(mem_filter.mp hx).2.2⟩
    intro hx
    obtain ⟨_,eq,ht⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by unfold bucket; rw [eq,e],ht⟩,eq⟩
  rw [(mem_filter.mp hx).2.1]

theorem fiber_mono {b j : ℕ} {S : Finset ℕ} {f g : ℕ → ℚ}
    (le : ∀ h ∈ S, f h ≤ g h) : fiberCost b j S f ≤ fiberCost b j S g := by
  exact sum_le_sum fun h hh => mul_le_mul_of_nonneg_right
    (le h (mem_filter.mp hh).1) (by unfold scale; positivity)

#print axioms side_fiber
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
