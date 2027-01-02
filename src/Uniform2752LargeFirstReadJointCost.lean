import Uniform2752LargeFirstReadRouteSites
import Uniform2752LargeFirstTrialSites
import Uniform2752LargeFirstRecordedSum
import Uniform2752LargeFirstReadRowCost
import Uniform2752LargeFirstReadPlaced
import Uniform2752LargeFirstReadNamedRows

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

section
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
end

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

variable {N : Type} [Fintype N] [DecidableEq N] [Subsingleton N]
    (fallback : Fin q) (date : N → ℕ) (near : L → N → Fin q)
    (hide : Contacts.Sieve.Small.Pick xs (List.ofFn a) → Prop) (b : ℕ)

local notation "ages" => age xs (List.ofFn a)
local notation "coords" => coordX xs (List.ofFn a)
local notation "pathR" => Event.path k r
local notation "row" => p.readRows k t r S c x fallback labels
  (observationPoint (trialSites k j r M xs m) (markerDate j ages)
    (markerSource pathR j ages coords) (guardSource pathR δ)) date near

def jointCost : ℚ :=
  rowCost (p := p) (x := x) (S := S) (r := r) (A := trialSites k j r M xs m)
    (markerDate j ages) (markerSource pathR j ages coords) (guardSource pathR δ)
    fallback labels date near hide b

theorem joint_bound (T : ℕ → Terms) (early : j < 36) (en : Enumerated xs)
    (mem : m ∈ plans pathR (routeDates pathR j M xs) j T)
    (pos : a ∈ Contacts.Sieve.Small.supported (P.len xs) univ)
    (adm : FirstCover.admissible k q b t)
    (stop : ∀ n, date n < 45)
    (fits : ∀ i ∈ records, ∀ z, let C := Refresh.sameSite (bundle45 k i.1.1) pathR z
                (∀ l, labels i.1.2.1 z = some l → l ∈ Ordering.freshSet C) ∧
                  (labels i.1.2.1 z).map (Ordering.turn C) = compulsory c z)
    (decline : ∀ i ∈ records, ∀ n, (Rank.decline pathR (date n)).witness
      (paths45 k i.1.1 (near i.1.2.1 n)) (pathR).dir)
    (forced : ∀ d, ∃ z, markerDate j ages z = (p.fixedPoint k t r c x d).start ∧
      ∀ i ∈ records, i.2.2 z = fixedLabel c (labels i.1.2.1) fallback d)
    (declined : ∀ n, ∃ z, markerDate j ages z = date n ∧ ∀ i ∈ records, i.2.2 z = near i.1.2.1 n)
    (safe : ∀ i ∈ records, ∀ z, (row).Safe i (.inl z))
    (blocked : ∀ z, hide z → ∀ i ∈ records, (row).closed (.inl z) i)
    (unique : ∀ i ∈ records, ∀ u ∈ records, i.2.2 = u.2.2 → i.1.2.1 = u.1.2.1) :
    ((records).card : ℚ) / Fintype.card (Draws k q) ≤
      Retained.Prefix.share (Event.width k) q S.card *
        jointCost P p k j t S δ r M c labels x xs m a fallback date near hide b := by
  have facts := sites_of_record P k j t S δ r M names live keep xs m a
  have placed := joint_placed P p k j t S δ r M c labels x live keep xs m a T early en mem pos
  refine row_count (p := p) (x := x) (r := r) (S := S) (A := trialSites k j r M xs m)
    (markerDate j ages) (markerSource pathR j ages coords) (guardSource pathR δ)
    fallback labels date near records hide b (Nat.zero_lt_of_lt fallback.isLt) adm ?_
    (fun i hi => (facts i.1 i.2.1 i.2.2 hi).2.2.1) unique
  intro nonempty
  refine ⟨placed_valid j ages coords δ fallback labels date near records placed nonempty
    stop ?_ decline forced declined safe,
    placed_layout j ages coords δ fallback labels date near records placed nonempty hide blocked⟩
  intro i hi
  have ok := facts i.1 i.2.1 i.2.2 hi
  exact p.active_of_names k t r S c labels x i.1.1 i.1.2.1 i.1.2.2.2
    ok.1.1 ok.2.2.1 ok.2.2.2.1 (fits i hi)

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
