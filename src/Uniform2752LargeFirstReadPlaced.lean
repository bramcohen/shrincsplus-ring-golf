import Uniform2752LargeFirstReadRowFrame

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix UnionLaw BoundaryFrame
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

variable {G N L : Type} {q h : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
    {A : Finset (ℕ × ℕ)} (j : ℕ) (ages : G → ℕ) (coords : G → ℤ) (δ : Fin h → Shift)
    (fallback : Fin q) (labels : L → Fin 11 → Option (Fin q))
    (date : N → ℕ) (near : L → N → Fin q)
    (D : Finset (RowData k q h t c L (↥A) G))

local notation "pathR" => Event.path k r
local notation "row" => p.readRows k t r S c x fallback labels
  (observationPoint A (markerDate j ages) (markerSource pathR j ages coords)
    (guardSource pathR δ)) date near

variable (sites : PlacedRows k r j ages coords δ D)
include sites

theorem placed_valid (live : D.Nonempty)
    (stop : ∀ n, date n < 45)
    (active : ∀ i ∈ D, p.Active k t r S c (labels i.1.2.1) x i.1.2.2.2 i.1.1)
    (decline : ∀ i ∈ D, ∀ n, (Rank.decline pathR (date n)).witness
      (paths45 k i.1.1 (near i.1.2.1 n)) (pathR).dir)
    (forced : ∀ a, ∃ z, markerDate j ages z = (p.fixedPoint k t r c x a).start ∧
      ∀ i ∈ D, i.2.2 z = fixedLabel c (labels i.1.2.1) fallback a)
    (declined : ∀ n, ∃ z, markerDate j ages z = date n ∧ ∀ i ∈ D, i.2.2 z = near i.1.2.1 n)
    (safe : ∀ i ∈ D, ∀ z, (row).Safe i (.inl z)) : (row).Valid D := by
  refine valid_rows _ _ _ fallback labels date near D
    (placed_geometry j ages coords δ D sites live) stop active ?_
    (fun i hi => sites.ordinary i hi) ?_ decline (fun i hi => sites.separate i hi) forced declined safe
  · intro i hi z
    exact (absolute_eq _ _ _ _).mp (sites.markers i hi z).2.2
  intro i hi g
  have hit := sites.shift i hi g
  rw [zero_add,sub_eq_iff_eq_add] at hit
  exact congrArg Fin.val hit

variable [Fintype G] [DecidableEq G] [DecidableEq N] [Fintype N] [Subsingleton N]

theorem placed_layout (live : D.Nonempty) (hide : G → Prop)
    (blocked : ∀ z, hide z → ∀ i ∈ D, (row).closed (.inl z) i) :
    (row).Layout D (firstGroup G (↥A) h) (usable G (↥A) h hide) isGuard :=
  layout_rows _ _ _ fallback labels date near D (placed_geometry j ages coords δ D sites live) hide
    (fun i hi => ordinary_center (sites.ordinary i hi) sites.dates)
    (fun i hi => ordinary_guard (sites.ordinary i hi) sites.dates _ δ (sites.shift i hi))
    blocked

#print axioms placed_valid
#print axioms placed_layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
