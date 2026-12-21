import Uniform2754IncompleteSideArcs
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward
variable {α : Type} (D : Cover.Band Spot) (tiles : Finset Spot) (g stop : ℤ)
  (K : Spot → (α → ℚ) → α → ℚ) (last : α → ℚ) (arc : ℤ → Spot → α → ℚ)

def priceAtState (r a : ℤ) (s : α) :=
  if r = stop then last s else
    ∑ z ∈ (outgoing D tiles g stop r).filter (fun z => a ≤ D.left z), arc r z s

structure StateTable : Prop where
  terminal : ∀ s, 0 ≤ last s
  nonneg : ∀ r, 0 ≤ r → r < stop → ∀ z ∈ outgoing D tiles g stop r, ∀ s, 0 ≤ arc r z s
  covers : ∀ r, 0 ≤ r → r < stop → ∀ z ∈ outgoing D tiles g stop r, ∀ s,
    K z (priceAtState D tiles g stop last arc (D.right z) (r+g+1)) s ≤ arc r z s

def scan (f : α → ℚ) : ℕ → ℤ → ℤ → α → ℚ
  | 0,_,r,s => if r = stop then f s else 0
  | n+1,l,r,s => (if r = stop then f s else 0) +
      ∑ z ∈ tiles.filter (fun z => (D.side stop).reaches g r z ∧ l < D.left z),
        K z (scan f n (r+g) (D.right z)) s

theorem scanBound (T : StateTable D tiles g stop K last arc)
    (mono : ∀ z ∈ tiles, Monotone (K z)) {f : α → ℚ} (endFee : f ≤ last)
    (n : ℕ) (l r : ℤ) (lo : 0 ≤ r) (hi : r ≤ stop) :
    scan D tiles g stop K f n l r ≤ priceAtState D tiles g stop last arc r (l+1) := by
  induction n generalizing l r with
  | zero =>
    intro s
    by_cases e : r = stop
    · simpa only [scan,priceAtState,if_pos e] using endFee s
    simp only [scan,priceAtState,if_neg e]
    exact sum_nonneg fun z hz => T.nonneg r lo (lt_of_le_of_ne hi e) z (mem_filter.mp hz).1 s
  | succ n ih =>
    intro s
    rw [scan,priceAtState]
    by_cases e : r = stop
    · subst r
      simp only
      rw [sum_eq_zero,add_zero]
      · exact endFee s
      intro z hz
      obtain ⟨_,⟨⟨_,cap⟩,_,adv⟩,_⟩ := mem_filter.mp hz
      exact (not_lt_of_ge cap adv).elim
    have lt := lt_of_le_of_ne hi e
    simp only [if_neg e,zero_add,outgoing,filter_filter,
      show ∀ x : ℤ, l+1 ≤ x ↔ l < x from fun x => by omega]
    refine sum_le_sum fun z hz => ?_
    obtain ⟨mem,live,_⟩ := mem_filter.mp hz
    have adv : r < D.right z := live.2.2
    have cap : D.right z ≤ stop := live.1.2
    exact le_trans (mono z mem (ih (r+g) (D.right z) (lo.trans adv.le) cap) s)
      (T.covers r lo lt z (mem_filter.mpr ⟨mem,live⟩) s)

#print axioms scanBound
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
