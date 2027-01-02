import Uniform2752LargeFirstReadRegion
import Uniform2752LargeFirstReadFootprint

/-! A specified guard occupies one of the six protected regions at date 44. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Refresh
open Finset Contacts Donor UnionLaw
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

open _root_.Short2755.Primary.RootGame.Alias29.PhysicalRanks (regions shifts)

variable {q h : ℕ} {w : Path} {p : Tapes (Fin q)}
    {A : Finset (ℕ × ℕ)} {f : A → Fin q}
    (ok : realizes p A f) (dates : ∀ v ∈ A, datedSite w v)

include ok dates

theorem ordinary_center (v : A) (hit : p.pos (f v) 44 = w.site 44) :
    v.val.1 ≤ 44 :=
  guard_date ok v (dates v.val v.property) (Or.inl hit)

theorem ordinary_guard (g : Fin h → Fin q) (δ : Fin h → Shift)
    (off : ∀ i, p.pos (g i) 44 - w.site 44 = 0 + siteOf (δ i))
    (i : Fin h) (v : A) (same : g i = f v) : v.val.1 ≤ 44 := by
  apply guard_date ok v (dates v.val v.property)
  right
  rw [← same]
  exact guard_region w _ _ (off i)

#print axioms ordinary_center
#print axioms ordinary_guard
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Refresh
