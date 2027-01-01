import Uniform2752LargeFirstReadWireOrdinary
import Uniform2752LargeFirstReadWireFlags
import Uniform2752LargeFirstReadBoardReserveSites
import Uniform2752LargeFirstReadBoardReserveRuns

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
    (e : ℕ) (K : Consts) (T : ℕ → Terms) (D : Finset (List Arc)) (d : ℕ)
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

theorem wire_account (hj : j < 36) (eqp : p = Recorded.price e j b)
    (hr : R = Recorded.firstRate e j b) (spec : TransportSpec e j b)
    (ok : passing j t M) (fit : room 29 t) (active : ready r x)
    (β front H : ℚ) (pos : 0 ≤ β) (hf : 0 ≤ H)
    (share : β * H * (1/2 : ℚ)^Fintype.card (Fixed c) * (1/2 : ℚ)^Fintype.card N = front)
    (en : ∀ xs ∈ D, Enumerated xs) (branch : ∀ xs ∈ D, xs ∈ triples ↔ b = true)
    (hd : d < 7) (table : ((upperRef 29 R (5-j) b Q29.K).getD d 0 : ℚ) / SCALE ≤ H)
    (valid : validDates date b j)
    (menu : ∀ s ∈ U, pointMenu w j s K (T s) (Recorded.spot e j b)
      (weights s) ((p.rates 1).price s)) :
    Nonempty (Account P p 1 j t δ r M c x date e K T D d β front) := by
  refine funded_account 1 p j t δ r M c x date e K T D d b R weights le_rfl (by decide) β front H
    pos hf share en branch hd table (density_nn w j T _ (ten_nn e j b)) ?_ ?_ ?_
    (reserve_decline 1 29 p j t δ r M c x date e T D d b R weights)
    (Recorded.spot e j b) (spot_nn e j b) ?_ menu
  · intro z live
    exact reserve_mark 1 29 p j t δ r M c x date e T D d b R weights z live
      (wire_mark p j t δ r M c x date e T D d b R en valid spec hj hr branch z live)
  · intro i
    exact reserve_guard 1 29 p j t δ r M c x date e T D d b R weights i
      (wire_guard p j t δ r M c x date e T D d b R en valid eqp spec ok i)
  · exact reserve_run 1 29 p j t δ r M c x date e T D d b R weights fit
      (wire_arrival p j t δ r M c x date e T D d b R en valid eqp spec ok active)
  intro i lo
  have bound := reserve_paid 1 29 p j t δ r M c x date e T D d b R weights i _
    (wire_paid p j t δ r M c x date e T D d b R en valid spec i lo)
  exact bound.trans_eq (by unfold Recorded.spot; ring)

#print axioms wire_account
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
