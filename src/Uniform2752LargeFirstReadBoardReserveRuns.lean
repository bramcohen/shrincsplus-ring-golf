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

theorem reserve_continue (z : X) (yes : (loc z).continued = true) :
    price z = 1 / 2^((loc z).finish-(loc z).start) := by
  rw [fullRate_continued loc rates (rootRate b j) a z yes]
  unfold base
  rw [if_pos yes]

theorem reserve_decline (n : N) : price (sink (.inr (.inr n))) ≤ 1/2 := by
  rw [reserve_continue k q p j t δ r M c x date m T D d b R a _ rfl]
  change 1 / (2:ℚ)^(date n+1-date n) ≤ _
  simp

theorem reserve_run (fit : room q t)
    (cap : ∀ u : Extras t c, limitAt (sink (.inr (.inl (.inr (.inl u)))))
      (((p.rates k).law u.1).price (t.state u.1.castSucc).2))
    (v : Runs t c) :
    price (sink (.inr (.inl v))) ≤ runRate r x (p.rates k).law v := by
  by_cases yes : (p.runPoint k t r c x v).continued = true
  · rw [continued_rate r x _ v yes]
    exact le_of_eq (reserve_continue k q p j t δ r M c x date m T D d b R a _ yes)
  rcases v with u|u|u
  · exact (yes rfl).elim
  · rw [extra_scale]
    exact reserve_nat k q p j t δ r M c x date m T D d b R a
      (sink (.inr (.inl (.inr (.inl u))))) rfl _
      (Reads.runRank_le fit (p.runPoint k t r c x) u) rfl _ (cap u)
  exact (yes rfl).elim

#print axioms reserve_decline
#print axioms reserve_run
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
