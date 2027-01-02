import Uniform2752LargeFirstReadBoardLiveFront
import Uniform2752LargeFirstReadBoardTarget
import Uniform2752LargeFirstReadAccountMake
import Uniform2752LargeFirstReadPointMenu
import Uniform2752LargeFirstReadRoomRanks
import Uniform2752LargeFirstReadRunScale

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

open UnionLaw Contacts.Sieve.Large Contacts.Sieve.Small.FirstBooks
open Uniform2752InteriorBandTariff
open Uniform2752InteriorBandSieveUpperRef (upperRef SCALE)
namespace Board

set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

section
variable {q h : ℕ} {N : Type} [Fintype N] [DecidableEq N] [Subsingleton N]
    (k : Fin 3) (p : Tariff) (j : ℕ) (t : Timeline) (δ : Fin h → Shift) (r : Ticket)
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

theorem funded_account (lo : 29 ≤ q) (hiq : q ≤ 45) (β front H : ℚ) (pos : 0 ≤ β) (hf : 0 ≤ H)
    (share : β * H * (1/2 : ℚ)^Fintype.card (Fixed c) * (1/2 : ℚ)^Fintype.card N = front)
    (en : ∀ xs ∈ D, Enumerated xs) (branch : ∀ xs ∈ D, xs ∈ triples ↔ b = true)
    (hd : d < 7) (table : ((upperRef q R (6-k.val-j) b (FirstBooks.K q)).getD d 0 : ℚ) / SCALE ≤ H)
    (ha : ∀ s i, 0 ≤ a s i)
    (first : ∀ z : Markers ys, firstLive P k j w z.choice.val →
      price (mark z) ≤ ((R-earlier w j z : ℕ) : ℚ) / 2048)
    (guard : ∀ i, price (sink (.inl i)) ≤ (p.terminalRate t : ℚ) / 2048)
    (runs : ∀ v, price (sink (.inr (.inl v))) ≤ runRate r x (p.rates k).law v)
    (decline : ∀ v, price (sink (.inr (.inr v))) ≤ 1/2)
    (B : ℕ → ℚ) (nn : ∀ i, 0 ≤ B i)
    (ordinary : ∀ i : Keys A, 7-k.val ≤ i.val.1 → price (paid i) ≤ B i.val.1)
    (menu : ∀ s ∈ U, pointMenu w j s K (T s) B (a s) ((p.rates k).price s)) :
    Nonempty (Account P p k j t δ r M c x date m K T D d β front) := by
  have hp : ∀ z : X, 0 ≤ price z :=
    fullRate_nn loc rates (rootRate b j) a (fun _ => base_nn ..) (rootRate_nn b j) ha
  refine ⟨makeAccount P p k j t δ r M c x date m K T D d β front H pos hf share
    (firstExtra loc (rootRate b j)) price (fun i => fromPaid (a i.val))
    (firstExtra_nn loc _ (rootRate_nn b j)) (fun i => fromPaid_nn (ha i.val))
    hp (fun _ => le_rfl) guard runs decline ?_ ?_⟩
  · exact fun i => point_menu w j U K T k i price (fromPaid (a i.val)) B (a i.val)
      _ hp (fromPaid_nn (ha _)) ((p.rates k).nonneg _) nn ordinary (fun _ => rfl)
      (menu i.val i.property)
  exact live_front k w j D d lo hiq b hd en branch loc (fun _ => rfl) guarded
    (board_target r x j U T δ date en) price H hp first table
end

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

end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
