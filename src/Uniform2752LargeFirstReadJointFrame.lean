import Uniform2752LargeFirstReadRouteSites
import Uniform2752LargeFirstTrialSites
import Uniform2752LargeFirstRecordedSum

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Batch Cases Refresh UnionLaw BoundaryFrame
open Contacts.Sieve.Large Contacts.Sieve.Small
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

theorem inside_list {n : ℕ} {a : Fin n → Marker}
    (mem : a ∈ Contacts.Sieve.Small.supported n univ) : ∀ y ∈ List.ofFn a, inside y := by
  intro y hy
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
  exact (mem_filter.mp mem).2 i

variable {q h : ℕ} {L : Type} [Fintype L] (P : Plan q) (p : Tariff)
    (k : Fin 3) (j : ℕ) (t : Timeline) (S : Finset (Fin q)) (δ : Fin h → Shift)
    (r : Ticket) (M : Fin 11 → Miss) (c : Change)
    (labels : L → Fin 11 → Option (Fin q)) (x : p.History k t c)
    (live : Draws k q → L → Prop)
    (keep : L → (xs : List Arc) → Fin xs.length → Fin q → Prop)
    (xs : List Arc)
    (m : ↥(routeDates (Event.path k r) j M xs) → Refresh.Pick)
    (a : Fin (P.len xs) → Marker)

local notation "names" => p.nameSet k q t r c labels x
local notation "records" => jointRecords P k j t S δ r M names live keep xs m a

theorem joint_placed (T : ℕ → Terms) (early : j < 36) (en : Enumerated xs)
    (mem : m ∈ plans (Event.path k r) (routeDates (Event.path k r) j M xs) j T)
    (pos : a ∈ Contacts.Sieve.Small.supported (P.len xs) univ) :
    PlacedRows k r j (age xs (List.ofFn a)) (coordX xs (List.ofFn a)) δ records := by
  have facts := sites_of_record P k j t S δ r M names live keep xs m a
  refine route_sites k r j δ xs (List.ofFn a) M T m records early en (inside_list pos) mem
    ?_ ?_ ?_ ?_
  · intro i hi
    exact (facts i.1 i.2.1 i.2.2 hi).2.2.2.2.2.2.1
  · intro i hi
    exact (facts i.1 i.2.1 i.2.2 hi).2.2.2.2.2.1
  · intro i hi
    exact (facts i.1 i.2.1 i.2.2 hi).1.2.1.1
  intro i hi
  exact (facts i.1 i.2.1 i.2.2 hi).1.2.1.2.2

#print axioms joint_placed
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
