import Uniform2752LargeFirstReadBoardReserve
import Uniform2752LargeFirstReadNearReserve
import Uniform2752LargeFirstReadTransportTotal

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

theorem wire_reserve (en : ∀ xs ∈ D, Enumerated xs) (valid : validDates date b j)
    (z : X) (fresh : (loc z).continued = false) (stop : (loc z).start ≤ 45)
    (guard : guarded z = true → (loc z).start = 44)
    (l f : ℕ) (rows : ∀ s ∈ U, s ≤ 35 → included j l f s) (limit : ℚ)
    (bill : wireBill e j b (loc z).start l f (guarded z) ≤ limit) :
    coveredAt z limit := by
  have dest := board_target r x j U T δ date en z fresh
  have nn := ten_nn e j b
  have paid_bound := paid_sum w j l f (guarded z) M (menuDomain w j T) weights
    (density_nn w j T _ nn) (density_support w j T _) (density_rooted w j T _)
    loc (fun _ => rfl) z fresh dest stop guard rows
  have transport := wire_total w e j b l f T (loc z) (guarded z) dest
  refine ⟨_,paid_bound.trans (div_le_div_of_nonneg_right transport
    (by unfold Retained.Prefix.scale; positivity)),?_⟩
  exact (add_le_add (add_le_add (initial_limit valid e (loc z) (guarded z)) le_rfl) le_rfl).trans bill

#print axioms wire_reserve
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
