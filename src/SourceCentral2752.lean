import SourceLaneUnion2752
import SourceFused2752

/-! SourceLean2752.md, Selecting the central coefficient in the all-load check. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
open Radius.Reuse.Later.Walk2752
open Radius.Reuse.Later.Walk2752.Source2752
open Terminal (sixRows tables)
open RetainPacked2752.Content (shiftUnion shiftUnion_eq)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

open RetainPacked2752.LaneFold (laneUnion laneUnion_eq)

def centralWidths (t : Fin 28) :=
  SourceTriple2752.check (firstLimit t 0) (firstLimit t 1) (firstLimit t 2)
    (laneUnion (t.val+1) sixRows (tables (t.val+1)) (protectedWeights (threeBase t))
      (setup (sourceCuts t) t))

def centralRow (t : Fin 28) : Bool :=
  (if 3 ≤ t.val+1 then decide (fusedNat t * 2^512 ≤ directLimit t * directDen t) else true) &&
  (if 6 ≤ t.val+1 then centralWidths t else true)

def centralCertificate := (List.finRange 28).all centralRow

theorem central_eq : centralCertificate = fusedCertificate := by
  have h : centralRow = fusedRow := by
    funext t
    simp only [centralRow, fusedRow, centralWidths, laneUnion_eq, shiftWidths]
  rw [centralCertificate, h, fusedCertificate]

theorem central_sound (h : centralCertificate = true) : DirectNumerators ∧ WalkNumerators :=
  fused_sound (central_eq.symm.trans h)

#print axioms central_eq
#print axioms central_sound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
