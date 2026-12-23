import Uniform2754LightBaseChord

/-! UNTESTED. Store the two endpoint bases. Floor the interpolated
natural upper bound, then add the fee tick only for positive bases. -/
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

def between (lo x hi left right : ℕ) :=
  if x = lo then left else if x = hi then right else
    min left (((hi-x)*left + (x-lo)*right) / (hi-lo))

def quoteBase (R q v : ℕ) := v * R + if v = 0 then 0 else feeDen q

theorem quote_mono (R q : ℕ) : Monotone (quoteBase R q) := by
  intro a b hab
  unfold quoteBase
  refine Nat.add_le_add (Nat.mul_le_mul_right R hab) ?_
  split_ifs <;> omega

def interpolate (F : FeeArrays) (R q b s p D lo x hi : ℕ) :=
  quoteBase R q (between lo x hi (F.base q b s p D lo) (F.base q b s p D hi))

variable {F : FeeArrays} {q : ℕ} {d : Fin 4} {m : Mask} {r b s p y D : ℕ}

theorem Valid.interpolate_bounds (ok : F.Valid q d m r b s p y D)
    (hs : s+b ≤ q) (hd : p+D ≤ b) (R lo x hi : ℕ) (hx : lo ≤ x) (hy : x ≤ hi) :
    coreFee R q d m r b s p y D x ≤ F.interpolate R q b s p D lo x hi ∧
    F.interpolate R q b s p D lo x hi ≤ F.fee R q b s p D lo := by
  rw [interpolate, ok.base_eq hs hd lo, ok.base_eq hs hd hi, ok.fee_eq hs hd]
  let f := coreBase q d m r b s p y D
  change quoteBase R q (f x) ≤ quoteBase R q (between lo x hi (f lo) (f hi)) ∧
    quoteBase R q (between lo x hi (f lo) (f hi)) ≤ quoteBase R q (f lo)
  have mono : f x ≤ f lo := by
    unfold f coreBase
    refine sum_le_sum fun c _ => ?_
    unfold coreRow
    refine sum_le_sum fun a _ => sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
    unfold laneCore
    split
    · exact le_rfl
    · exact Nat.mul_le_mul_right _ (sleep_mono _ _ (Nat.sub_le_sub_left hx _) _)
  refine ⟨quote_mono R q ?_, quote_mono R q ?_⟩
  · unfold between
    split
    · subst x; exact le_rfl
    split
    · subst x; exact le_rfl
    refine le_min mono ((Nat.le_div_iff_mul_le (by omega : 0 < hi-lo)).2 ?_)
    rw [Nat.mul_comm (f x)]
    exact base_chord q d m r b s p y D lo x hi hx hy
  · unfold between
    split
    · exact le_rfl
    split
    · subst x; exact mono
    exact min_le_left _ _

#print axioms Valid.interpolate_bounds
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
