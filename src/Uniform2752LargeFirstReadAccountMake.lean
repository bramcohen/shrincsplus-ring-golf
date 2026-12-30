import Uniform2752LargeFirstReadAccount
import Uniform2752LargeFirstReadJointMenu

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


local notation "E" => Board.excess loc
local notation "choices" => (fun i : Keys U => Refresh.menu w j (Subtype.val i) (T (Subtype.val i)))

def makeAccount (front first : ℚ) (pos : 0 ≤ β) (hf : 0 ≤ first)
    (share : β * first * (1/2 : ℚ)^Fintype.card (Fixed c) *
      (1/2 : ℚ)^Fintype.card N = front)
    (inc price : X → ℚ) (α : ↥U → X → ℚ)
    (hi : ∀ z, 0 ≤ inc z) (ha : ∀ i z, 0 ≤ α i z) (hp : ∀ z, 0 ≤ price z)
    (cap : ∀ z, rates z + inc z + (∑ i, ∑ a, α i a * E a z) ≤ price z)
    (guard : ∀ i, price (sink (.inl i)) ≤ (p.terminalRate t : ℚ) / 2048)
    (runs : ∀ a, price (sink (.inr (.inl a))) ≤ runRate r x (p.rates k).law a)
    (decline : ∀ a, price (sink (.inr (.inr a))) ≤ 1/2)
    (ord : ∀ i J, (∑ m ∈ choices i, if J ⊆ sites i m then
        ordinaryWeight k w K T U i m * plain price (sites i m) else 0) ≤
      (p.rates k).price i.val * ∏ z ∈ J, α i z)
    (joint : namedHeads ys marks (firstWeight P k j w 1) price E first inc) :
    Account P p k j t δ r M c x date b K T D d β front where
  v := menuRoot ys marks (firstWeight P k j w β) E (fun _ => 0) (β * first)
    (fun y _ => first_nn P k j w β pos y) (excess_nn loc) (fun _ => le_rfl) (mul_nonneg pos hf)
  u i := menuRoot (choices i) (sites i) (ordinaryWeight k w K T U i) E (α i)
    ((p.rates k).price i.val) (fun m _ => ordinary_nn k w K T U i m)
    (excess_nn loc) (ha i) ((p.rates k).nonneg _)
  one _ := rfl
  many _ _ := rfl
  edge := rfl
  common _ := rfl
  inc := inc
  price := price
  hi := hi
  cap := cap
  ord i J := by
    dsimp only [menuRoot]
    rw [acquire_menu]
    exact ord i J
  joint := by
    apply simultaneous_of_named _ ys marks (firstWeight P k j w β) price inc
      (fun _ => rfl) (fun y _ => first_nn P k j w β pos y) hp
    intro R
    dsimp only [menuRoot]
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (joint R) pos)
    rw [mul_sum]
    refine sum_le_sum fun y _ => le_of_eq ?_
    unfold firstWeight
    split <;> ring
  nn := hp
  guard := guard
  runs := runs
  decline := decline
  ordinaryH _ := rfl
  firstH := share

#print axioms makeAccount
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
