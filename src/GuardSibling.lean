import FullGuard
import TrioEnvelopePair
namespace Short2755.Primary.FullGuard
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys)
open Trio.Joint TrioCross
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 15000

-- B04 supplies the contact witnesses, B05 and B07 pay their weights.
-- The caller bounds only a common mask and count, never the actual sibling fee.
structure Rows (i : Fin 31) (a b : ℕ) (W : Type) [Fintype W] where
  ev : Phys → W → Fin (load i) → Event
  cost : Phys → W → ℚ
  nn : ∀ x w, 0 ≤ cost x w
  assign : ∀ x B, 0 < umean (Matrix (load i)) (fullScore i keep x B) →
    ∃ w, (∀ j, wire (B j) ∈ (ev x w j).paths) ∧
    ∃ f : Matrix (load i) → ℚ, umean (Matrix (load i)) f ≤ cost x w ∧
      ∀ R, ∃ z : ℚ, ∃ l : List Trio.Knot, ∃ H : ℕ,
        0 ≤ z ∧ joined i B R x ≤ z * (l.map Trio.Knot.val).prod ∧
        (contacts i x B).card ≤ H ∧ ∀ n ≤ H, coin n (highPair z l) ≤ f R
  total : ∀ x, (∑ w, cost x w * ∏ j, (ev x w j).price) ≤
    ActiveCert.size i / 2^48 * Trio.envelope (Trio.scaledOut a) (Trio.scaledOut b) x

theorem rowsCap {i : Fin 31} {a b : ℕ} {W : Type} [Fintype W] (hi : load i ≤ 18)
    (r : Rows i a b W) : TrioCross.cap i (fullScore i keep) a b := by
  apply viaEvents i r.ev r.cost r.nn _ r.total
  intro x B hp
  obtain ⟨w,marks,f,u,h⟩ := r.assign x B hp
  refine ⟨w,le_trans (umean_mono ?_) u,marks⟩
  intro R
  obtain ⟨z,l,H,hz,hm,hh,up⟩ := h R
  exact coveredCoin i hi x B R z l H (f R) hz hm hh up

def three (f : (i : Fin 31) → Helpers i → Matrix (load i) → ℚ) :=
  TrioCross.amount 6 (f 6) + TrioCross.amount 7 (f 7) + TrioCross.amount 8 (f 8)

theorem paySiblings {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (u : Rows 6 31122398 6047846323 A) (v : Rows 7 56690458 10687364659 B)
    (w : Rows 8 101305099 18520534825 C) :
    three mixed ≤ 27117961/10^12 + three (fullEarlier keep) := by
  have h := threeFull keep (rowsCap (by decide) u) (rowsCap (by decide) v) (rowsCap (by decide) w)
  unfold three
  rw [splitInteractions,splitInteractions,splitInteractions,
      ←exactAmount,←exactAmount,←exactAmount]
  linarith only [h]
#print axioms paySiblings
end
end Short2755.Primary.FullGuard
