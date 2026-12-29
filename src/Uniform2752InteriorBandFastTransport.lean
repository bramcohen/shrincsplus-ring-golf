import Uniform2752InteriorBandPhysicalTransport
import Uniform2752InteriorBandBoundedDot

/-! Apply the certified integer table to the physical transport. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
open BandSites Finset Uniform2752InteriorBandTransport
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι : Type} [Fintype ι] {L : Layout ι} {w : Target}

theorem fast_transport {rs : List (List ℕ)} (ok : fullRows rs) (D : ℕ)
    (I : Finset Slot) (y : ι) (upper : ι → ℚ)
    (h : Ready w L.first (L.atSite y) (pricesAt rs D))
    (fit : ∀ t ∈ I.erase L.first,
      let b := L.atSite y
      let n := b.role.date - t.val
      n ∈ lags (decide (b.role = .guard)) →
      ∃ p : ι → Port, Set.InjOn p (L.model.sitesOf t) ∧
        (∀ j ∈ L.model.sitesOf t, Represents w t (L.atSite j) (p j)) ∧
        (∀ j ∈ L.model.sitesOf t, 0 ≤ upper j ∧ upper j ≤ pricesAt rs D n (slot (p j))))
    {F : Fast} (cert : Certified F (decide ((L.atSite y).role = .guard))) :
    L.transport I upper y ≤
      (fast F (decide ((L.atSite y).role = .guard)) rs : ℚ) / D := by
  have pos : ∀ n i, 0 ≤ pricesAt rs D n i := by
    intro n i
    unfold pricesAt vector
    positivity
  refine (physical_transport I y upper h pos fit (bounds_of_rows ok _ D)).trans ?_
  rw [transport_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (transport_le_fast cert rs)) (by positivity)

#print axioms fast_transport
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
