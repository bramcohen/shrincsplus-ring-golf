import Uniform2754IncompleteD1SweepBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open Forest

structure SweepTable (g : ℤ) (b : ℕ) (d : ℤ) (w : Spot → ℚ) (C : ℕ) where
  live : ℤ → ℤ → Prop
  value : ℕ → ℤ → ℤ → Bool → ℕ → ℚ
  pos : ∀ l y, live l y → 0 ≤ l
  child : ∀ l y, live l y → ∀ z ∈ moves g b d l y, live (y+d) ((arcs g b).right z)
  base : ∀ l y, live l y → ∀ need r, Forest.replay g b d w 0 l y need r ≤ value 0 l y need r
  nn : ∀ c < C, ∀ y need r i, 0 ≤ value (c+1) i y need r
  down : ∀ c < C, ∀ l y, live l y → ∀ need r i, l ≤ i → i < y+d →
    value (c+1) (i+1) y need r ≤ value (c+1) i y need r
  pay : ∀ c < C, ∀ l y, live l y → ∀ need r, ∀ z ∈ moves g b d l y,
    liftMark (w z) (value c (y+d) ((arcs g b).right z) (need && decide (z.1+1 ≠ b))) r +
      value (c+1) ((arcs g b).left z) y need r ≤
      value (c+1) ((arcs g b).left z - 1) y need r

theorem liftBound {x : ℚ} (hx : 0 ≤ x) {f u : ℕ → ℚ} (h : ∀ r, f r ≤ u r) (r : ℕ) :
    liftMark x f r ≤ liftMark x u r := by
  cases r with
  | zero => exact h 0
  | succ r => exact add_le_add (h _) (mul_le_mul_of_nonneg_left (h r) hx)

namespace SweepTable
variable {g d : ℤ} {b C : ℕ} {w : Spot → ℚ} (T : SweepTable g b d w C)
    (hw : ∀ z, 0 ≤ w z)
include hw

theorem bound (c : ℕ) (hc : c ≤ C) (l y : ℤ) (live : T.live l y) (need : Bool) (r : ℕ) :
    Forest.replay g b d w c l y need r ≤ T.value c l y need r := by
  induction c generalizing l y need r with
  | zero => exact T.base l y live need r
  | succ c ih =>
    refine sweepCeiling (T.pos l y live) w c r need (fun i => T.value (c+1) i y need r)
      (T.nn c hc y need r) (T.down c hc l y live need r) ?_
    intro z hz
    exact (add_le_add (liftBound (hw z)
      (ih (by omega) _ _ (T.child l y live z hz) _) r) le_rfl).trans
        (T.pay c hc l y live need r z hz)

theorem root (c : ℕ) (hc : c ≤ C) (need : Bool) (r : ℕ)
    (live : ∀ z ∈ moves g b d (-1) 0, T.live d ((arcs g b).right z)) :
    Forest.replay g b d w (c+1) (-1) 0 need r ≤
      ∑ z ∈ moves g b d (-1) 0, liftMark (w z)
        (T.value c d ((arcs g b).right z) (need && decide (z.1+1 ≠ b))) r := by
  rw [Forest.replay,zero_add]
  exact sum_le_sum fun z hz => liftBound (hw z) (T.bound hw c hc _ _ (live z hz) _) r

#print axioms root
end SweepTable
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
