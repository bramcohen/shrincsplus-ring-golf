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

/-- A mirror may use a different split depth for each row. For loads
above 19 it must still use the plan's cuts in place of the saved settings. -/
theorem packedLoads_eq_mirror (cuts : Thresholds) (depth : ℕ)
    (base : Fin 28 → Fin 3 → ℕ → Menu) (t : Fin 28) (d : ℕ) (M : BankLoad)
    (mirror : packed t d (base t) = M) :
    packedLoads cuts depth base t =
      ({ M with cuts := if t.val ≤ 18 then settingsAt t else cuts } : BankLoad).load t := by
  calc
    _ = (packedAt cuts d (base t) t).load t :=
      (load_depth (packedAt cuts depth (base t) t) t d).symm
    _ = _ := by unfold packedAt; rw [mirror]

#print axioms packedLoads_eq_mirror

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

theorem pooledCeiling_le_of_rows (A : Fin 28 → FittedLoad)
    (rows : Fin 28 → ℕ → ℕ → ℕ) (cap : Fin 28 → ℕ)
    (checked : ∀ t : Fin 28, 2 ≤ t.val → ∀ b < 8, ∀ i < 3,
      (((A t).inputs t).bill t b i).2 ≤ rows t b i)
    (totals : ∀ t : Fin 28, 2 ≤ t.val →
      ((List.range 24).map fun j => rows t (j/3) (j%3)).sum ≤ cap t * 10^6) :
    FittedLoad.pooledCeiling (A) ≤ ∑ t, cap t := by
  unfold FittedLoad.pooledCeiling
  refine sum_le_sum fun t _ => ?_
  split
  · rename_i lo
    exact TicketInputs.ceiling_of_rows ((A t).inputs t)
      t (rows t) (cap t) (checked t lo) (totals t lo)
  · exact Nat.zero_le _

#print axioms pooledCeiling_le_of_rows

/-- The expensive comparisons are independent for each load, stage
and width. The final budget uses only small integer totals. -/
theorem packed_retained_of_rows {budget : ℚ} (now : Current)
    {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values}
    (good : GridInvoice.Accepted grid K Y) (cuts : Thresholds)
    (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (depth : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu)
    (rows : Fin 28 → ℕ → ℕ → ℕ) (cap : Fin 28 → ℕ)
    (checked : ∀ t : Fin 28, 2 ≤ t.val → ∀ b < 8, ∀ i < 3,
      (((packedLoads cuts depth base t).inputs t).bill t b i).2 ≤ rows t b i)
    (totals : ∀ t : Fin 28, 2 ≤ t.val →
      ((List.range 24).map fun j => rows t (j/3) (j%3)).sum ≤ cap t * 10^6)
    (room : GridInvoice.charge grid K Y + ((∑ t, cap t : ℕ) : ℚ) / 10^9 ≤ budget) :
    (∑ i : Fin 26, retainedAt i) ≤ budget + 123/1000 := by
  have pooled := pooledCeiling_le_of_rows (packedLoads cuts depth base) rows cap checked totals
  refine packed_retained now good cuts flight depth base (le_trans (add_le_add le_rfl ?_) room)
  exact div_le_div_of_nonneg_right (by exact_mod_cast pooled) (by positivity)

#print axioms packed_retained_of_rows
#print axioms packed_retained
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
