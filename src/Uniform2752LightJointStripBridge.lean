import Uniform2754LightJointStrip
import Uniform2752LightStripDigitBridge
import Uniform2752LightAdvanceFixedBridge

/-! UNTESTED. Both uses of arrivals and the low continuation are projections of one numeric strip. The marked menu differs only in the first stage. -/
set_option autoImplicit false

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


open FittedLoad (Arrivals labelView)
open _root_.Uniform2754.LightNumericBill (JointStrip Strips)

def TileData.joint (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu)
    (T : Arrivals) (S : Stock) (i : Fin 3) (k : ℕ) : JointStrip :=
  let F := D.load t base
  let A := D.stripInputs t base T S i k
  { base := F.base i
    tag := D.tags i
    slots := D.slots i
    extra := D.extra i
    hits := D.hits i
    last := fun h k x y z a c d => F.last h ⟨k,x,y,z,a,c,d⟩ * H (t.val+1)
    first := A.first
    ordinary := A.ordinary
    wild := A.wild
    counts := A.counts
    lanes := fun b h => (S i b).lanes h k
    tail := fun b => (S i b).last k }

theorem TileData.joint_inputs (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu)
    (T : Arrivals) (S : Stock) (i : Fin 3) (k : ℕ) :
    (D.joint t base T S i k).inputs k = D.stripInputs t base T S i k := by
  have menu : (D.joint t base T S i k).ticket = (D.stripInputs t base T S i k).menu := by
    funext b
    by_cases h : b = 1
    · subst b
      rfl
    · simp only [JointStrip.ticket, JointStrip.stock, joint, stripInputs,
        FittedLoad.markedInputs, if_neg h] <;> rfl
  rw [JointStrip.inputs, menu] <;> rfl

theorem TileData.joint_check (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu)
    (T : Arrivals) (S : Stock) (s : Strips) (i : Fin 3) (k : ℕ) :
    (D.joint t base T S i k).check (t.val+1) i k s = D.liveStrip t base T S s i k := by
  rw [JointStrip.check, joint_inputs, liveStrip_eq]
  simp only [FittedLoad.liveFullTile_eq_fixed] <;> rfl

#print axioms TileData.joint_check
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
