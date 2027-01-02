import ReaderOwnerSides2752
import ReaderOwnerSideReads2752
import ReaderOwnerSlots2752
import Uniform2752NonceMixedHalf
import Uniform2752NonceMixedSide

/-! Instantiate both comparisons at the bounded probe. See NonceSideReads2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf RiscvZkvm.Rv64
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (height)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (LocalSeek Paid OrdinaryRows MixedData SideReads commonNonce)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Slot History copyLabels)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

theorem mixedReads {x : Paid} {y : ℕ} {g : Hash} {L : Finset (Slot (height x.p))}
    {a a₀ b s v : MachineState} (rows : OrdinaryRows x a) (hist : History x.h x.p a L s)
    (start : LocalSeek x.p y b) (data : MixedData (height x.p) a₀ b s v)
    (same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (Ordered.canonical x.p) g)
    (o : Fin (height x.p).count) (j : Fin 2) (k : Fin 25)
    (bound : k.val < (width x.p).length ⟨j.val,by omega⟩) (sq : SquareTable.Correct s) :
    SideReads x.h g x.p o j k L s v := by
  let own : Owner x.p := ⟨o.val,by rw [snapshotSize]; exact o.isLt⟩
  let side : Fin 6 := ⟨j.val,by omega⟩
  have ht : side.val < 2 := j.isLt
  let ix : Rank x.p side := ⟨k.val,bound⟩
  refine ⟨data.high,data.degrees,?_,?_⟩
  · intro c d u w H j' n l r tag key left right
    have base : MixedData (height x.p) a b s v :=
      ⟨copyLabels (height x.p) hist.copy,data.right,data.high,data.degrees⟩
    have eq := key.symm.trans (commonNonce l.tableHigh k.isLt j'.isLt)
    rcases show j' = 0 ∨ j' = 1 by omega with rfl|rfl
    · exact (mixedArm rows start tag same (base.move l r) own ht ix false n
        (eq.trans (sq k false)) left right).1
    · exact (mixedArm rows start tag same (base.move l r) own ht ix true n
        (eq.trans (sq k true)) left right).1
  · intro M c d u w H l r grow cache tag nl nr hl hr ls lv mw mz lw rw' lz rz
    have next := grow.advance hist
    have ok : SquareTable.Correct c := SquareTable.preserve sq (fun z lo _ =>
      (next.copy.tableHigh z (by omega)).trans (hist.copy.tableHigh z (by omega)).symm)
    exact (mixedHalfCall rows start tag same next cache own.isLt ix rfl
      (nl.symm.trans (ok k false)) (nr.symm.trans (ok k true)) hl hr ls lv mw mz lw rw' lz rz).1

#print axioms mixedReads

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (tipLimit)

theorem mixedProbeReads {x : Paid} {y : ℕ} {g : Hash} {L : Finset (Slot (height x.p))}
    {a a₀ b s v : MachineState} (rows : OrdinaryRows x a) (hist : History x.h x.p a L s)
    (start : LocalSeek x.p y b) (data : MixedData (height x.p) a₀ b s v)
    (same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (Ordered.canonical x.p) g)
    {w : MachineState} {pc : BitVec 64} {F B N : ℕ}
    (entry : _root_.Alias29.U2752.Signer.OwnerMenu.Entry w pc F B N) (limit : N < tipLimit (height x.p))
    (o : Fin (height x.p).count) :
    _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides.ProbeReads x.h g x.p (_root_.Alias29.U2752.Signer.OwnerMenu.args w F B N) o L s v := by
  intro M c d l r grow i k key
  have next := grow.advance hist
  obtain ⟨bound,sq⟩ := mixedSide rows next entry limit (snapshotSize x.p) i k key
  exact mixedReads rows next start (data.move l r) same o i k bound sq

#print axioms mixedProbeReads
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
