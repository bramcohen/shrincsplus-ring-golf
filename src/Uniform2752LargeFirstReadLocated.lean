import Uniform2752LargeFirstReadGeometry

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {G N L : Type} {q h : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
  {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
  {A : Finset (ℕ × ℕ)} (age src : G → ℕ) (endSite : Fin h → ℕ)

variable (fallback : Fin q) (labels : L → Fin 11 → Option (Fin q))
    (date : N → ℕ) (near : L → N → Fin q)
    (D : Finset (RowData k q h t c L (↥A) G))
    (geom : PositionedSites (Event.path k r) A age src endSite)

local notation "row" => p.readRows k t r S c x fallback labels
  (observationPoint A age src endSite) date near

include geom

theorem row_safe (i : RowData k q h t c L (↥A) G)
    (hit : ∀ v : ↥A, ((paths45 k i.1.1 (i.2.1 v)).site v.val.1).val = v.val.2)
    (first : ∀ z, (row).Safe i (.inl z))
    (z : Observations G (↥A) h) (early : ((row).point z).start < 44) : (row).Safe i z := by
  rcases z with z|v|g
  · exact first z
  · intro tie
    exact ((geom.ordinary v.val v.property).2.1 ((hit v).symm.trans tie)).elim
  exact (Nat.lt_irrefl 44 early).elim

theorem row_center_stop
    (stop : ∀ i ∈ D, ∀ v : ↥A, (paths45 k i.1.1 (i.2.1 v)).site 44 =
        (Event.path k r).site 44 → v.val.1 ≤ 44)
    (z : Observations G (↥A) h) : (row).centerStop D (.inl z) := by
  intro i hi atCenter
  rcases z with z|v|g
  · exact (geom.first z).1
  · exact stop i hi v atCenter
  exact le_rfl

theorem row_guard_closed [DecidableEq N] [Subsingleton N] (i : RowData k q h t c L (↥A) G) (g : Fin h)
    (stop : ∀ v : ↥A, i.1.2.2.1 g = i.2.1 v → v.val.1 ≤ 44) :
    (row).closed (.inr (.inr g)) i := by
  apply (row).closed_guard (.inr (.inr g)) i rfl
  intro y eq
  rcases y with z|v|g
  · exact (geom.first z).1
  · exact stop v eq
  exact le_rfl

#print axioms row_safe
#print axioms row_center_stop
#print axioms row_guard_closed
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
