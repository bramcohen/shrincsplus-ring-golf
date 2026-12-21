import Uniform2754ChainLateProofPointRate
import Uniform2754ChainLateProofOrigins

/-! A recorded displacement supplies both the geometric return hypothesis
and the exact charge for the released lane. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable {k : Fin 3} {j r : ℕ} {x y : Ticket} {d : ℤ}

theorem faceOffset (lo : -4 ≤ d) (hi : d ≤ 4) (h : face k x y j r d) :
    offsetAt (Event.path k x) (Event.path k y) r d.natAbs := by
  unfold face FrameOf.atSite releaseFrame at h
  simp only [orient,size,pow_zero,one_mul,sub_self,add_zero,Geometry.same] at h
  unfold offsetAt forward
  split at h <;> omega

theorem faceCenter (lo : -4 ≤ d) (hi : d ≤ 4) (h : face k x y j r d) :
    together k x y r ↔ d = 0 := by
  have e := faceOffset lo hi h
  unfold offsetAt forward at e
  unfold together
  rw [Fin.ext_iff]
  omega

theorem faceFee (hr : 1 ≤ r) (lo : -4 ≤ d) (hi : d ≤ 4) (h : face k x y j r d) :
    rawFactor k x y j r = (releaseFee d.natAbs : ℚ) := by
  by_cases e : together k x y r
  · rw [(faceCenter lo hi h).mp e]
    simp [rawFactor,e,releaseFee]
  have ne : d ≠ 0 := fun h0 => e ((faceCenter lo hi h).mpr h0)
  rw [factorAt hr e lo hi h]
  interval_cases d <;> norm_num [priorFee,releaseFee] at *

#print axioms faceOffset
#print axioms faceFee
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
