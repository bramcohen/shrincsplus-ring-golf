import Uniform2754IncompleteSideFlagTable
import Uniform2754IncompleteSideFlagJoin
import Uniform2754IncompleteSideGeometricKey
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
namespace Stem.Layout.Backward
namespace FlagWeights
open _root_.Uniform2754.SideEval.Wide
set_option maxHeartbeats 700000
set_option maxRecDepth 24000

variable {s : Four.Spec} (R : s.Run (s.L-1)) (T : s.Run s.L)

theorem pairAt (g : s.Valid) (len : 1 ≤ s.L) (len' : s.L ≤ 1024)
    (last : s.last = 2048-s.L) (y : ℤ) (hy : y ∈ Icc (0:ℤ) (2048-s.L)) :
    SidePair s.L y (markStep s.age s.price (envelope s.L s.h s.cap y.toNat))
      (markStep s.age s.price (mirrorEnvelope s.L s.h s.cap y)) Geometric.finish ∅
      ((R.chargeAt T y.toNat:ℚ) / 2^152) := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp hy
  have size : 1024 ≤ s.last := by omega
  have hf : ∀ a, 0 ≤ Geometric.finish a := fun a =>
    add_nonneg (finishNN a) (by split <;> norm_num)
  let r := s.last-y.toNat
  have sm : r < 2048 := by unfold r; omega
  obtain ⟨b,tb,pb⟩ := tableAt (flip := true) (D := intervals.flip 2048)
    T g (Nat.sub_le _ _) size sm (rightEnds sm)
    (fun z hz => reflectedRight z ((slotsMem z).mp hz).1)
    (fun z hz => reflectedLeft z ((slotsMem z).mp hz).1) hf
  have small : y.toNat < 2048 := by omega
  obtain ⟨a,ta,pa⟩ := tableAt (flip := false) (D := intervals)
    R g (by omega : y.toNat ≤ s.last) size small (leftEnds small)
    (fun _ _ => rfl) (fun _ _ => rfl) (combinedNN T hf r true)
  have rate : sideRate s (s.last-y.toNat) true = mirrorEnvelope s.L s.h s.cap y := by
    unfold sideRate mirrorEnvelope
    rw [show s.last-y.toNat = 2048-y.toNat-s.L by omega]
    rfl
  have er : ((s.last-y.toNat:ℕ):ℤ) = 2048-y-s.L := by omega
  rw [rate,er] at tb
  rw [er] at pb
  have eg : ((s.L-1:ℕ):ℤ) = (s.L:ℤ)-1 := by omega
  have ey : (y.toNat:ℤ) = y := by omega
  rw [eg,ey] at ta pa
  exact ⟨b,a,_,tb,pb,ta,(pa ∅).trans_eq (pairedScore R T _)⟩

#print axioms pairAt
end FlagWeights
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
