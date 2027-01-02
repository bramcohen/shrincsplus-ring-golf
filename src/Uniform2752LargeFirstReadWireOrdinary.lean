import Uniform2752LargeFirstReadWireDates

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
    (p : Tariff) (j : ℕ) (t : Timeline) (δ : Fin h → Shift) (r : Ticket)
    (M : Fin 11 → Miss) (c : Change) (x : p.History 1 t c) (date : N → ℕ)
    (e : ℕ) (T : ℕ → Terms) (D : Finset (List Arc)) (d : ℕ)
    (b : Bool) (R : ℕ)
local notation "U" => paidDates j M c
local notation "w" => Event.path 1 r
local notation "P" => firstPlan 29 R
local notation "ys" => bundles P D d
local notation "A" => pool w U j T
local notation "X" => Board t c (Markers ys) (Keys A) N h
local notation "loc" => locations x (marked (D := ys) w j) (pointOf (B := A)) (guardSource w δ) date r
local notation "weights" => density w j T (tenPrices e j b)
local notation "coveredAt" => coversRate 1 29 p j t δ r M c x date e T D d b R weights

open Retained

theorem wire_ordinary (en : ∀ xs ∈ D, Enumerated xs) (valid : validDates date b j)
    (spec : TransportSpec e j b) (z : X) (fresh : (loc z).continued = false)
    (lo : 6 ≤ (loc z).start) (hi : (loc z).start ≤ 45) (ng : guarded z = false)
    (limit : ℚ) (le : (Recorded.dated e j b (loc z).start : ℚ) / 32 ≤ limit) :
    coveredAt z limit := by
  refine wire_reserve p j t δ r M c x date e T D d b R en valid z fresh hi
    (by simp [ng]) ((loc z).start/4) 7 (fun s _ hs => included_all j _ s hs) limit ?_
  rw [ng]
  exact (spec.ordinary _ lo hi).trans le

theorem wire_paid (en : ∀ xs ∈ D, Enumerated xs) (valid : validDates date b j)
    (spec : TransportSpec e j b) (i : Keys A) (lo : 6 ≤ i.val.1) :
    coveredAt (paid i) ((Recorded.dated e j b i.val.1 : ℚ) / 32) :=
  wire_ordinary p j t δ r M c x date e T D d b R en valid spec (paid i)
    rfl lo (paid_range w j M c T i) rfl _ le_rfl

theorem wire_mark (en : ∀ xs ∈ D, Enumerated xs) (valid : validDates date b j)
    (spec : TransportSpec e j b) (hj : j < 36) (hr : R = Recorded.firstRate e j b)
    (branch : ∀ xs ∈ D, xs ∈ triples ↔ b = true)
    (z : Markers ys) (live : firstLive P 1 j w z.choice.val) :
    coveredAt (mark z) R := by
  obtain ⟨lo,hi⟩ := marker_range w j R D d b branch z
  refine wire_ordinary p j t δ r M c x date e T D d b R en valid spec (mark z)
    rfl (live.2 z.slot) ?_ rfl _ ?_
  · change (marked w j z).start ≤ 45
    split at hi <;> omega
  have bound := Recorded.dated_le e j b _ lo hi
  rw [← hr] at bound
  rw [div_le_iff₀ (by norm_num),mul_comm]
  exact_mod_cast bound

#print axioms wire_ordinary
#print axioms wire_paid
#print axioms wire_mark
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
