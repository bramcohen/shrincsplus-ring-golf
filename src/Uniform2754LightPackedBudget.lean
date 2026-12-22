import Uniform2754LightPackedInvoice

/-! UNTESTED. The small loads select the saved grid settings. At
the remaining loads use the given threshold checks directly. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open PhysicalSum.ChainRim.Temperature (Current)
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace BankLoad

def packedAt (cuts : Thresholds) (depth : ℕ) (base : Fin 3 → ℕ → Menu) (t : Fin 28) :
    BankLoad :=
  { packed t depth base with cuts := if t.val ≤ 18 then settingsAt t else cuts }

theorem packedAt_valid (cuts : Thresholds) (depth : ℕ) (base : Fin 3 → ℕ → Menu)
    (t : Fin 28) (flight : 19 ≤ t.val → Reuse.Check grid cuts t) :
    ((packedAt cuts depth base t).load t).Unpacked t := by
  have ok : (packedAt cuts depth base t).Valid (t.val+1) := by
    have ref := packed_valid t depth base
    exact ⟨ref.cut, ref.fees, ref.cold, ref.lanes, ref.weight⟩
  refine ok.unpacked (t := t) ?_ ?_ ?_
  · intro i m _ g j _
    exact Nat.zero_lt_one.trans_le (le_max_left 1 (base i m g j))
  · intro small
    change (if t.val ≤ 18 then settingsAt t else cuts) = settingsAt t
    exact if_pos small
  · intro large
    change Reuse.Check grid (if t.val ≤ 18 then settingsAt t else cuts) t
    rw [if_neg (by omega)]
    exact flight large

def packedLoads (cuts : Thresholds) (depth : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu)
    (t : Fin 28) : FittedLoad :=
  (packedAt cuts depth (base t) t).load t

theorem packed_retained {budget : ℚ} (now : Current)
    {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values}
    (good : GridInvoice.Accepted grid K Y) (cuts : Thresholds)
    (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (depth : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu)
    (room : GridInvoice.charge grid K Y +
      (FittedLoad.pooledCeiling (packedLoads cuts depth base) : ℚ) / 10^9 ≤ budget) :
    (∑ i : Fin 26, retainedAt i) ≤ budget + 123/1000 :=
  FittedLoad.retained_unpacked now good (packedLoads cuts depth base)
    (fun t _ => packedAt_valid cuts depth (base t) t (flight t)) room

#print axioms packed_retained
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
