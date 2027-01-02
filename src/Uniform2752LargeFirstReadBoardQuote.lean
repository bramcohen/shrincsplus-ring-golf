import Uniform2752LargeFirstReadBoardGeometry
import Uniform2752LargeFirstReadBoardTerm

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 10000
open BoundaryFrame UnionLaw Contacts.Sieve.Large Contacts.Sieve.Small
open Uniform2752InteriorBandTariff
namespace Board

open Donor

variable {q h : ℕ} {L N : Type} [Fintype N] [DecidableEq N] [Subsingleton N]
    (P : Plan q) (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (S : Finset (Fin q))
    (δ : Fin h → Shift) (r : Ticket) (M : Fin 11 → Miss) (c : Change)
    (labels : L → Fin 11 → Option (Fin q)) (x : p.History k t c)
    (fallback : Fin q) (date : N → ℕ) (near : L → N → Fin q) (b : ℕ)
    (K : Consts) (T : ℕ → Terms) (D : Finset (List Arc)) (U : Finset ℕ) (d : ℕ) (β : ℚ)

local notation "w" => Event.path k r
local notation "ys" => bundles P D d
local notation "A" => pool w U j T
local notation "X" => Board t c (Markers ys) (Keys A) N h
local notation "loc" => locations x (marked (D := ys) w j) (pointOf (B := A)) (guardSource w δ) date r
local notation "rates" => Board.base k q b date loc (earlier w j)
  (Reads.runRank t c (p.runPoint k t r c x))
local notation "marks" => (firstSites ys : Bundle P → Finset X)
local notation "sites" => (fun (i : Keys U) m => ordinary A (pickSites w (Subtype.val i) m) : Keys U → Refresh.Pick → Finset X)

/-- One history, including the guard and arrival sinks. The remaining
bounds involve only the two root estimates and incoming prices. -/
theorem quote_bill (hide : ∀ y : Bundle P, Positions y → Prop)
    (pos : 0 ≤ β) (en : ∀ xs ∈ D, Enumerated xs)
    (apart : j ∉ U) (fixed : ∀ xs ∈ D, nearTag xs = d → routeDates w j M xs = U)
    (v : Root X) (u : ↥U → Root X)
    (one : ∀ Z, v.coeff Z = menuCoefficient ys marks (firstWeight P k j w β) Z)
    (many : ∀ i Z, (u i).coeff Z =
      menuCoefficient (Refresh.menu w j i.val (T i.val)) (sites i) (ordinaryWeight k w K T U i) Z)
    (edge : v.edge = Board.excess loc) (common : ∀ i, (u i).edge = v.edge)
    (inc price : X → ℚ) (hi : ∀ a, 0 ≤ inc a)
    (cap : ∀ z, rates z + inc z + (∑ i, ∑ a, (u i).a a * (u i).edge a z) ≤ price z)
    (ord : ∀ i, selective (u i) price)
    (joint : v.simultaneous price inc) :
    taggedPrice P k j K T D r M d β (fun xs m a =>
      jointCost P p k j t S δ r M c labels x xs m a fallback date near (hide ⟨xs,a⟩) b) ≤
      v.H * (∏ i, (u i).H) * plain price sinks := by
  refine tag_root P k j K T D r M d β _ U apart fixed marks (firstWeight P k j w β)
    sites (ordinaryWeight k w K T U) v u one many (Board.eligible loc) ?_
    common rates inc price (Board.base_nn _ _ _ _ _ _ _) hi cap ord joint sinks ?_
  · intro y hy n hn
    obtain ⟨hx,sm⟩ := mem_sigma.mp hy
    have origin := in_frame hy hn loc (fun _ => rfl) (fun _ => rfl)
      (en y.1 (mem_filter.mp hx).1) sm
    exact ⟨separated hy hn,fun i z a ha v hv e =>
      edge_date (origin i a ha) (origin z v hv) e⟩
  · intro xs hx tag e m hm a ha
    have hy : (⟨xs,a⟩ : Bundle P) ∈ ys := mem_sigma.mpr ⟨mem_filter.mpr ⟨hx,tag⟩,ha⟩
    rw [edge]
    exact joint_term P p k j t S δ r M c labels x fallback date near b K T ys U β
      pos xs a hy (hide ⟨xs,a⟩) e m hm

#print axioms quote_bill
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
