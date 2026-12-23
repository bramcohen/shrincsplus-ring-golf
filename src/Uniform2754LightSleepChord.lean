import Uniform2754LightSleepDrop

/-! UNTESTED. Cross-multiply the endpoint interpolation so the
calculation uses natural numbers only and never rounds down early. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Reuse WideFinal
open _root_.Uniform2754.LightCost (sumTo)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FeeArrays

private theorem span_bounds (f g : ℕ → ℕ) (step : ∀ i, f i = f (i+1) + g i)
    (mono : Antitone g) (a b : ℕ) (ab : a ≤ b) :
    f b + (b-a)*g b ≤ f a ∧ f a ≤ f b + (b-a)*g a := by
  induction b, ab using Nat.le_induction with
  | base => simp
  | succ b ab ih =>
    have x := mono ab
    have y : g (b+1) ≤ g b := mono (Nat.le_succ b)
    have z := Nat.mul_le_mul_left (b-a) y
    have e := step b
    simp only [show b+1-a=b-a+1 by omega, add_mul, one_mul]
    omega

def Chord (f : ℕ → ℕ) : Prop :=
  ∀ lo x hi : ℕ, lo ≤ x → x ≤ hi →
    (hi-lo)*f x ≤ (hi-x)*f lo + (x-lo)*f hi

theorem sleep_chord (f : ℕ → ℕ) (n j : ℕ) :
    Chord (fun gap => sleepy f n (n-gap) j) := by
  intro lo x hi hx hy
  let a := fun gap => sleepy f n (n-gap) j
  have bounds := span_bounds a (saving f n j) (sleep_drop f n j) (saving_anti f n j)
  have l := Nat.mul_le_mul_left (hi-x) (bounds lo x hx).1
  have r := Nat.mul_le_mul_left (x-lo) (bounds x hi hy).2
  change (hi-lo)*a x ≤ (hi-x)*a lo + (x-lo)*a hi
  rw [show hi-lo=hi-x+(x-lo) by omega]
  linarith only [l, r]

#print axioms sleep_chord
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
