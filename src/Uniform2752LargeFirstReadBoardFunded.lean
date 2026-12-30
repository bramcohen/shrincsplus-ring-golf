import Uniform2752LargeFirstReadBoardLiveFront
import Uniform2752LargeFirstReadBoardTarget
import Uniform2752LargeFirstReadAccountMake
import Uniform2752LargeFirstReadPointMenu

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
    (m : ℕ) (K : Consts) (T : ℕ → Terms) (D : Finset (List Arc)) (d : ℕ)
    (b : Bool) (R : ℕ) (a : ℕ → ℕ × ℕ → ℚ)
local notation "U" => paidDates j M c
local notation "w" => Event.path 1 r
local notation "P" => firstPlan 29 R
local notation "ys" => bundles P D d
local notation "A" => pool w U j T
local notation "X" => Board t c (Markers ys) (Keys A) N h
local notation "loc" => locations x (marked (D := ys) w j) (pointOf (B := A)) (guardSource w δ) date r
local notation "rates" => Board.base 1 29 m date loc (earlier w j)
  (Reads.runRank t c (p.runPoint 1 t r c x))
local notation "price" => fullRate loc rates (rootRate b j) a U

theorem funded_account (β front H : ℚ) (pos : 0 ≤ β) (hf : 0 ≤ H)
    (share : β * H * (1/2 : ℚ)^Fintype.card (Fixed c) * (1/2 : ℚ)^Fintype.card N = front)
    (en : ∀ xs ∈ D, Enumerated xs) (branch : ∀ xs ∈ D, xs ∈ triples ↔ b = true)
    (hd : d < 7) (table : ((upperRef 29 R (5-j) b Q29.K).getD d 0 : ℚ) / SCALE ≤ H)
    (ha : ∀ s i, 0 ≤ a s i)
    (first : ∀ z : Markers ys, firstLive P 1 j w z.choice.val →
      price (mark z) ≤ ((R-earlier w j z : ℕ) : ℚ) / 2048)
    (guard : ∀ i, price (sink (.inl i)) ≤ (p.terminalRate t : ℚ) / 2048)
    (runs : ∀ v, price (sink (.inr (.inl v))) ≤ runRate r x (p.rates 1).law v)
    (decline : ∀ v, price (sink (.inr (.inr v))) ≤ 1/2)
    (B : ℕ → ℚ) (nn : ∀ i, 0 ≤ B i)
    (ordinary : ∀ i : Keys A, 6 ≤ i.val.1 → price (paid i) ≤ B i.val.1)
    (menu : ∀ s ∈ U, pointMenu w j s K (T s) B (a s) ((p.rates 1).price s)) :
    Nonempty (Account P p 1 j t δ r M c x date m K T D d β front) := by
  have hp : ∀ z : X, 0 ≤ price z :=
    fullRate_nn loc rates (rootRate b j) a (fun _ => base_nn ..) (rootRate_nn b j) ha
  refine ⟨makeAccount P p 1 j t δ r M c x date m K T D d β front H pos hf share
    (firstExtra loc (rootRate b j)) price (fun i => fromPaid (a i.val))
    (firstExtra_nn loc _ (rootRate_nn b j)) (fun i => fromPaid_nn (ha i.val))
    hp (fun _ => le_rfl) guard runs decline ?_ ?_⟩
  · exact fun i => point_menu w j U K T 1 i price (fromPaid (a i.val)) B (a i.val)
      _ hp (fromPaid_nn (ha _)) ((p.rates 1).nonneg _) nn ordinary (fun _ => rfl)
      (menu i.val i.property)
  exact live_front w j D d b hd en branch loc (fun _ => rfl) guarded
    (board_target r x j U T δ date en) price H hp first table

#print axioms funded_account
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
