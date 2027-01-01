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

include geom

theorem valid_rows
    (stop : ∀ n, date n < 45)
    (active : ∀ i ∈ D, p.Active k t r S c (labels i.1.2.1) x i.1.2.2.2 i.1.1)
    (markers : ∀ i ∈ D, ∀ z, ((paths45 k i.1.1 (i.2.2 z)).site (age z)).val = src z)
    (ordinary : ∀ i ∈ D, ∀ v : ↥A, ((paths45 k i.1.1 (i.2.1 v)).site v.val.1).val = v.val.2)
    (guards : ∀ i ∈ D, ∀ g, ((paths45 k i.1.1 (i.1.2.2.1 g)).site 44).val = endSite g)
    (decline : ∀ i ∈ D, ∀ n, (Rank.decline (Event.path k r) (date n)).witness
      (paths45 k i.1.1 (near i.1.2.1 n)) (Event.path k r).dir)
    (separate : ∀ i ∈ D, Function.Injective (fun z =>
      (observationDate A h age z,(row).obs z i)))
    (forced : ∀ a, ∃ z, age z = (p.fixedPoint k t r c x a).start ∧
      ∀ i ∈ D, i.2.2 z = fixedLabel c (labels i.1.2.1) fallback a)
    (declined : ∀ n, ∃ z, age z = date n ∧ ∀ i ∈ D, i.2.2 z = near i.1.2.1 n)
    (safe : ∀ i ∈ D, ∀ z, (row).Safe i (.inl z)) : (row).Valid D := by
  refine (row).valid_of_schedule D isGuard (observation_target _ _ _ _ geom)
    (fun z => ⟨rfl,rfl,observation_stop _ _ _ _ geom z⟩) stop active ?_ decline
    (fun i hi _ _ eq same => separate i hi (Prod.ext eq same)) ?_ ?_ ?_
  · intro i hi z
    apply point_witness
    rcases z with z|v|g
    · exact markers i hi z
    · exact ordinary i hi v
    exact guards i hi g
  · intro _ _ a
    obtain ⟨z,time,hl⟩ := forced a
    exact ⟨.inl z,time,hl⟩
  · intro _ _ n
    obtain ⟨z,time,hl⟩ := declined n
    exact ⟨.inl z,time,hl⟩
  intro i hi
  exact row_safe age src endSite fallback labels date near geom i (ordinary i hi) (safe i hi)

#print axioms valid_rows
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
