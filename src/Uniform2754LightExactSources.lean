import Uniform2754LightSourceSplit

/-! UNTESTED. The exact source functions need no per-window check. With `first := (A.load t).first` and
`last := (A.load t).last` the paid tile and both high price tiles compare the stored load with itself, so
`sourceSplit_exact` holds for every `(k, x)` (the paid tile alone makes the disjunction true). `sources_exact` is the `sources`
premise of the sparse terminal for these functions, with no `TileData`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad

theorem priceTile_exact (A : BankLoad) (t : Fin 28) (h : Bool) (k x : ℕ) :
    A.priceTile t 0 (fun F => F.last h) ((A.load t).last h) k x = true := by
  simp [priceTile, windowTile, load_depth]

theorem paidTile_exact (A : BankLoad) (t : Fin 28) (k x : ℕ) :
    ((({ A with depth := 0 } : BankLoad).load t).inputs t).paidTile (t.val+1) (A.load t).first k x = true := by
  have e : ((({ A with depth := 0 } : BankLoad).load t).inputs t).first = (A.load t).first := by
    rw [load_depth]
    rfl
  simp [TicketInputs.paidTile, e]

/-- With the actual low and high source functions of the stored load, `sourceSplit` holds for every `(k, x)`:
the paid tile compares the load with itself, and both high tiles compare `last h` with `last h`. -/
theorem sourceSplit_exact (A : BankLoad) (t : Fin 28) (k x : ℕ) :
    A.sourceSplit t (A.load t).first (A.load t).last k x = true := by
  unfold sourceSplit
  rw [paidTile_exact, priceTile_exact A t false, priceTile_exact A t true]
  rfl

theorem sources_exact (A : BankLoad) (t : Fin 28) :
    ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      A.sourceSplit t (A.load t).first (A.load t).last k x = true :=
  fun k _ x _ => sourceSplit_exact A t k x

#print axioms sourceSplit_exact
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
