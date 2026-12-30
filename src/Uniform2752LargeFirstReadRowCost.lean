import Uniform2752LargeFirstReadOnTime
import Uniform2752LargeFirstReadRowLayout
import Uniform2752RetainedPrefixOrder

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

variable [Fintype G] [DecidableEq G] [DecidableEq N] [Fintype N] [Subsingleton N]

variable (hide : G → Prop) (m : ℕ)

def rowOrder := (Retained.Prefix.enumerate (fun v => priority ((row).loc v))).choose

/-- Zero is sound because any row yields OnTime by Reads.on_time
(using reach_width and reach_time) and embeds the first markers
into Fin q via its last component, so row_count has an empty
record set whenever either test fails. -/
def rowCost : ℚ :=
  if (row).OnTime ∧ Fintype.card G ≤ q then
    (row).bill (rowOrder (p := p) (x := x) (S := S) (r := r) (A := A)
    age src endSite fallback labels date near) m (firstGroup G (↥A) h)
      (usable G (↥A) h hide) isGuard
  else 0

theorem row_count [Fintype L] (hq : 0 < q) (adm : FirstCover.admissible k q m t)
    (tests : D.Nonempty → (row).Valid D ∧
      (row).Layout D (firstGroup G (↥A) h) (usable G (↥A) h hide) isGuard)
    (same : ∀ i ∈ D, ∀ z, (i.1.1 z).1 = Event.owner k r ↔ z ∈ S)
    (unique : ∀ i ∈ D, ∀ j ∈ D, i.2.2 = j.2.2 → i.1.2.1 = j.1.2.1) :
    (D.card : ℚ) / Fintype.card (Fin q → Donor.Tape45 (Event.width k)) ≤
      Retained.Prefix.share (Event.width k) q S.card *
        rowCost (p := p) (x := x) (S := S) (r := r) (A := A)
          age src endSite fallback labels date near hide m := by
  unfold rowCost
  split
  case isFalse late =>
    by_cases ne : D.Nonempty
    · obtain ⟨i,hi⟩ := ne
      obtain ⟨valid,layout⟩ := tests ⟨i,hi⟩
      have size := Fintype.card_le_of_injective i.2.2 i.2.2.injective
      rw [Fintype.card_fin] at size
      exact (late ⟨(row).on_time D valid isGuard i hi layout.frame layout.endAt,size⟩).elim
    simp [not_nonempty_iff_eq_empty.mp ne]
  exact (row).count D _ m _ _ _ hq adm
    (Retained.Prefix.enumerate (fun v => priority ((row).loc v))).choose_spec
    tests same (recover_rows p k t r S c x fallback labels _ date near D unique)

#print axioms row_count
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
