import Uniform2752LargeFirstReadGeometry
import Uniform2752LargeFirstReadRegion
import Uniform2752RetainedPrefixPoints

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset Contacts Retained.Prefix BoundaryFrame UnionLaw
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {q h : ℕ} {G : Type} (w : Path) (j : ℕ) (δ : Fin h → Shift)
    (ages : G → ℕ) (coords : G → ℤ)

def markerDate (j : ℕ) (ages : G → ℕ) (z : G) := j+1+ages z

def markerSource (z : G) := absolute (frame w j) (ages z) (1024+coords z)

def guardSource (z : Fin h) := (siteOf (δ z) + w.site 44).val

theorem static_sites (early : j < 36) (young : ∀ z, ages z ≤ 8)
    (p : Tapes (Fin q)) (e : G → Fin q)
    (hit : ∀ z, (frame w j).marker p (j+1) (ages z) (coords z) (e z))
    (A : Finset (ℕ × ℕ))
    (ordinary : ∀ v ∈ A, v.1 ≤ 45 ∧ v.2 ≠ Rank.arrivalSite w v.1 ∧
      Donor.normalTarget w v.1 v.2) :
    PositionedSites w A (markerDate j ages) (markerSource w j ages coords) (guardSource w δ) := by
  refine ⟨?_,ordinary,?_⟩
  · intro z
    have age := young z
    obtain ⟨lo,hi,mark⟩ := hit z
    refine ⟨by unfold markerDate; omega,j,ages z+1,?_,by unfold markerDate; omega,by omega⟩
    unfold markerSource
    rw [← (absolute_eq _ _ _ _).mp mark]
    exact placed_first w j _ _ _ lo hi mark
  intro z
  exact guard_distant w (siteOf (δ z) + w.site 44) (δ z) (by simp)

#print axioms static_sites
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
