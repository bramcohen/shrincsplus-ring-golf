import Uniform2752LargeFirstReadLocated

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

def usable (G F : Type) (h : ℕ) [Fintype G] [Fintype F] (hide : G → Prop) :
    Finset (Observations G F h) :=
  univ.filter (Sum.elim (fun z => ¬hide z) (Sum.elim (fun _ => True) (fun _ => False)))

include geom

theorem layout_rows (hide : G → Prop)
    (center : ∀ i ∈ D, ∀ v : ↥A, (paths45 k i.1.1 (i.2.1 v)).site 44 =
        (Event.path k r).site 44 → v.val.1 ≤ 44)
    (guarded : ∀ i ∈ D, ∀ g, ∀ v : ↥A, i.1.2.2.1 g = i.2.1 v → v.val.1 ≤ 44)
    (blocked : ∀ z, hide z → ∀ i ∈ D, (row).closed (.inl z) i) :
    (row).Layout D (firstGroup G (↥A) h) (usable G (↥A) h hide) isGuard := by
  refine ⟨row_center_stop age src endSite fallback labels date near D geom center,?_,
    observation_target _ _ _ _ geom,?_,?_⟩
  · intro z g
    rcases z with z|v|i
    · exact Bool.noConfusion g
    · exact Bool.noConfusion g
    rfl
  · intro i _
    exact first_inj p k t r S c x fallback labels (observationPoint A age src endSite) date near i
  intro z miss i hi
  rcases z with z|v|g
  · apply blocked z _ i hi
    by_contra hn
    exact miss (mem_filter.mpr ⟨mem_univ _,hn⟩)
  · exact (miss (mem_filter.mpr ⟨mem_univ _,trivial⟩)).elim
  exact row_guard_closed age src endSite fallback labels date near geom i g (guarded i hi g)

#print axioms layout_rows
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
