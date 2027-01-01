import Uniform2752LargeFirstReadBoardFunded
import Uniform2752LargeFirstReadRoomRanks
import Uniform2752LargeFirstReadRunScale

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

def coversRate (z : X) (limit : ℚ) : Prop :=
  ∃ y : ℚ, ordinaryExtra loc a U z ≤ y / Retained.Prefix.scale (loc z) ∧
    initialCost k q m date (loc z) (guarded z) + rootRate b j (guarded z) (loc z).start + y ≤ limit

theorem reserve_le (z : X) (fresh : (loc z).continued = false) (n : ℕ) (hn : n ≤ q)
    (eq : rates z = max 0 (basic k q m date (loc z) (guarded z) n))
    (limit : ℚ) (cap : coversRate k q p j t δ r M c x date m T D d b R a z limit) :
    price z ≤ (limit - n) / Retained.Prefix.scale (loc z) := by
  obtain ⟨y,inc,le⟩ := cap
  exact fullRate_bound loc rates (rootRate b j) a z fresh k q m date n hn eq limit y inc le

theorem reserve_nat (z : X) (fresh : (loc z).continued = false) (n : ℕ) (hn : n ≤ q)
    (eq : rates z = max 0 (basic k q m date (loc z) (guarded z) n))
    (limit : ℕ) (cap : coversRate k q p j t δ r M c x date m T D d b R a z limit) :
    price z ≤ ((limit - n : ℕ) : ℚ) / Retained.Prefix.scale (loc z) := by
  refine (reserve_le k q p j t δ r M c x date m T D d b R a z fresh n hn eq limit cap).trans
    (div_le_div_of_nonneg_right ?_ (Retained.Prefix.scale_pos _).le)
  by_cases small : n ≤ limit
  · rw [Nat.cast_sub small]
  exact (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge small))).trans (Nat.cast_nonneg _)

#print axioms reserve_nat
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
