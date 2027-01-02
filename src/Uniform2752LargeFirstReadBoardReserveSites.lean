import Uniform2752LargeFirstReadBoardReserve

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

open UnionLaw Contacts.Sieve.Large Contacts.Sieve.Small.FirstBooks
open Uniform2752InteriorBandTariff
open Uniform2752InteriorBandSieveUpperRef (upperRef SCALE)
namespace Board

variable {h : ℕ} {N : Type} [Fintype N] [DecidableEq N] [Subsingleton N]
    (k : Fin 3) (q : ℕ) (p : Tariff) (j : ℕ) (t : Timeline) (δ : Fin h → Shift) (r : Ticket)
    (M : Fin 11 → Miss) (c : Change) (x : p.History k t c) (date : N → ℕ)
    (m : ℕ) (K : Consts) (T : ℕ → Terms) (D : Finset (List Arc)) (d : ℕ)
    (b : Bool) (R : ℕ) (a : ℕ → ℕ × ℕ → ℚ)
local notation "U" => paidDates j M c
local notation "w" => Event.path k r
local notation "P" => firstPlan q R
local notation "ys" => bundles P D d
local notation "A" => pool w U j T
local notation "X" => Board t c (Markers ys) (Keys A) N h
local notation "loc" => locations x (marked (D := ys) w j) (pointOf (B := A)) (guardSource w δ) date r
local notation "rates" => Board.base k q m date loc (earlier w j)
  (Reads.runRank t c (p.runPoint k t r c x))
local notation "price" => fullRate loc rates (rootRate b j) a U

local notation "limitAt" => coversRate k q p j t δ r M c x date m T D d b R a

theorem reserve_mark (z : Markers ys) (live : firstLive P k j w z.choice.val)
    (cap : limitAt (mark z) R) :
    price (mark z) ≤ ((R-earlier w j z : ℕ) : ℚ) / 2048 := by
  have hr : earlier w j z ≤ q := (Reads.firstRank_le _ _).trans live.1
  have bound := reserve_nat k q p j t δ r M c x date m T D d b R a (mark z) rfl
    (earlier w j z) hr rfl R cap
  have eq : Retained.Prefix.scale (loc (mark z)) = 2048 := by
    change Retained.Prefix.scale (marked w j z) = 2048
    simp [Retained.Prefix.scale,marked,atMarker,atPoint]
  rwa [eq] at bound

theorem reserve_guard (i : Fin h) (cap : limitAt (sink (.inl i)) (p.terminalRate t)) :
    price (sink (.inl i)) ≤ (p.terminalRate t : ℚ) / 2048 := by
  have bound := reserve_le k q p j t δ r M c x date m T D d b R a (sink (.inl i)) rfl 0
    (Nat.zero_le q) rfl _ cap
  have eq : Retained.Prefix.scale (loc (sink (.inl i))) = 2048 := by
    change Retained.Prefix.scale (atPoint 44 (guardSource w δ i)) = 2048
    simp [Retained.Prefix.scale,atPoint]
  simpa only [eq,Nat.cast_zero,sub_zero] using bound

theorem reserve_paid (i : Keys A) (u : ℚ) (cap : limitAt (paid i) u) :
    price (paid i) ≤ u / 2048 := by
  have bound := reserve_le k q p j t δ r M c x date m T D d b R a (paid i) rfl 0
    (Nat.zero_le q) rfl _ cap
  have eq : Retained.Prefix.scale (loc (paid i)) = 2048 := by
    change Retained.Prefix.scale (pointOf i) = 2048
    simp [Retained.Prefix.scale,pointOf,atPoint]
  simpa only [eq,Nat.cast_zero,sub_zero] using bound

#print axioms reserve_mark
#print axioms reserve_guard
#print axioms reserve_paid
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
