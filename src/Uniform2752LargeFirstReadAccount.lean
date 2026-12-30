import Uniform2752LargeFirstReadBoardQuote
import Uniform2752LargeFirstReadSinkBudget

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
    (K : Consts) (T : ℕ → Terms) (D : Finset (List Arc)) (d : ℕ) (β : ℚ)

local notation "U" => paidDates j M c
local notation "w" => Event.path k r
local notation "ys" => bundles P D d
local notation "A" => pool w U j T
local notation "X" => Board t c (Markers ys) (Keys A) N h
local notation "loc" => locations x (marked (D := ys) w j) (pointOf (B := A)) (guardSource w δ) date r
local notation "rates" => Board.base k q b date loc (earlier w j)
  (Reads.runRank t c (p.runPoint k t r c x))
local notation "marks" => (firstSites ys : Bundle P → Finset X)
local notation "sites" => (fun (i : Keys U) m => ordinary A (pickSites w (Subtype.val i) m) : Keys U → Refresh.Pick → Finset X)


structure Account (front : ℚ) where
  v : Root X
  u : ↥U → Root X
  one : ∀ Z, v.coeff Z = menuCoefficient ys marks (firstWeight P k j w β) Z
  many : ∀ i Z, (u i).coeff Z =
      menuCoefficient (Refresh.menu w j i.val (T i.val)) (sites i) (ordinaryWeight k w K T U i) Z
  edge : v.edge = Board.excess loc
  common : ∀ i, (u i).edge = v.edge
  inc : X → ℚ
  price : X → ℚ
  hi : ∀ a, 0 ≤ inc a
  cap : ∀ z, rates z + inc z + (∑ i, ∑ a, (u i).a a * (u i).edge a z) ≤ price z
  ord : ∀ i, selective (u i) price
  joint : v.simultaneous price inc

  nn : ∀ z, 0 ≤ price z
  guard : ∀ i, price (sink (.inl i)) ≤ (p.terminalRate t : ℚ) / 2048
  runs : ∀ a, price (sink (.inr (.inl a))) ≤ runRate r x (p.rates k).law a
  decline : ∀ a, price (sink (.inr (.inr a))) ≤ 1/2
  ordinaryH : ∀ i, (u i).H = (p.rates k).price i.val
  firstH : v.H * (1/2 : ℚ)^Fintype.card (Fixed c) * (1/2 : ℚ)^Fintype.card N = front

theorem account_bill (hide : ∀ y : Bundle P, Positions y → Prop)
    (pos : 0 ≤ β) (en : ∀ xs ∈ D, Enumerated xs)
    (fixed : ∀ xs ∈ D, nearTag xs = d → routeDates w j M xs = U)
    (hc : timed c) (ok : passing j t M) (unit : (p.rates k).price j = 1)
    (front : ℚ) (a : Account P p k j t δ r M c x date b K T D d β front) :
    taggedPrice P k j K T D r M d β (fun xs m a =>
      jointCost P p k j t S δ r M c labels x xs m a fallback date near (hide ⟨xs,a⟩) b) ≤
      front * ((p.terminalRate t : ℚ) / 2048)^h * (∏ z, p.netPrice k t c j z (M z)) *
        ∏ y, (1 / (p.volume k t r c x y : ℚ)) := by
  have apart : j ∉ U := by rw [paid_erase j M hc]; exact notMem_erase _ _
  refine (quote_bill P p k j t S δ r M c labels x fallback date near b K T D U d β
    hide pos en apart fixed a.v a.u a.one a.many a.edge a.common a.inc a.price a.hi
    a.cap a.ord a.joint).trans ?_
  simp only [a.ordinaryH]
  exact sink_budget r x j M a.price hc ok unit a.nn a.guard a.runs a.decline
    a.v.H front a.v.hh a.firstH

#print axioms account_bill
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
