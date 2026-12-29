import HT3WorkspaceFirst
import HT3LaunchRouteLoaded2752

/-! Compose the caller frame across fresh groups and both continuations
of the frame-64 comparison. -/

namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {h : Hash} {m : Mode} {s t u v x z y : MachineState}
  {i j k n c f : Nat}
  {seed : BitVec 128} {ra sp d l r : Word} {w : List Word}

namespace Group

theorem Tip.callerFrame (a : Tip m h s u v w j d) : CallerFrame u v := by
  obtain ⟨t,_,e,_,out⟩ := a.trace
  obtain ⟨x,scan,_,rest⟩ := out.scan
  intro q b
  rw [rest _ (by rw [e.frame]; exact b.frame a.bounds.2.le)]
  rcases scan with ⟨_,_,same⟩ | ⟨i,bad,_⟩
  · exact (same q).trans (e.keep q b.packet (b.record a.slot))
  · omega

theorem Crossed.callerFrame (a : Crossed m s u v w j l) (hj : j ≤ 824) : CallerFrame u v :=
  fun q b => a.keep q (b.cursor hj)

theorem PairRun.callerFrame (a : PairRun m h s u v w j l r d) : CallerFrame u v := by
  obtain ⟨_,_,_,_,_,left,_,cross,_,right,_,join⟩ := a.trace
  have first := left.callerFrame.trans (cross.callerFrame a.bounds.2.le)
  exact (first.trans right.callerFrame).trans (join.callerFrame a.bounds.2.le a.slot)

theorem FourRun.callerFrame {ds : Addresses} (a : FourRun m h s u v w j ds n) :
    CallerFrame u v := by
  obtain ⟨_,_,_,_,_,_,left,_,cross,_,down,_,_,right,_,join⟩ := a.trace
  have first := left.callerFrame.trans (cross.callerFrame a.bounds.2.le)
  have second := (CallerFrame.descend down).trans right.callerFrame
  exact (first.trans second).trans (join.callerFrame a.bounds.2.le a.slot)

theorem Compared.callerFrame (a : Compared m x z j l r) (hj : j ≤ 824) : CallerFrame x z :=
  fun q b => a.keep q (b.cursor hj)

theorem Drained.callerFrame (a : Drained m s u v w j) (hj : j ≤ 824) : CallerFrame u v :=
  fun q b => a.keep q (b.cursor hj)

theorem Retry.callerFrame (a : Retry m s z y) : CallerFrame z y :=
  fun q b => a.keep q (b.cursor (by decide))

theorem Rise.callerFrame (a : Rise m h s x z y) : CallerFrame z y := by
  obtain ⟨_,join,_,up⟩ := a.trace
  have put := join.update.callerFrame join.pair.frame (by decide) (by unfold slotOK; decide)
  exact put.trans (.step up (by decide))

theorem NextGroup.callerFrame (a : NextGroup m h s x z y) : CallerFrame z y := by
  obtain ⟨_,_,_,_,_,rise,_,_,_,_,_,_,_,down⟩ := a.trace
  exact rise.callerFrame.trans (.descend down)

theorem Route.lastFrame (a : Route m h s v x z y i j n) : CallerFrame z y := by
  rcases a.outcome with ⟨_,_,_,_,miss⟩ | ⟨_,_,_,_,hit⟩
  · exact miss.callerFrame
  · exact hit.callerFrame

/-- The prefix, both sides of the comparison and the resumed search
are all cuts of the same traversal. -/
theorem Route.callerFrames (a : Route m h s v x z y i j n) (start : Loaded m h seed ra sp s) :
    CallerFrame s v ∧ CallerFrame s x ∧ CallerFrame s z ∧ CallerFrame s y := by
  obtain ⟨_,_,_,_,four,second,d⟩ := a.history
  have prior := (four.callerFrame start).trans second.callerFrame
  have seek := prior.trans d.before.seek.callerFrame
  have left := seek.trans d.before.group.callerFrame
  have right := left.trans (d.compared.callerFrame (by decide))
  exact ⟨seek,left,right,right.trans a.lastFrame⟩

#print axioms PairRun.callerFrame
#print axioms FourRun.callerFrame
#print axioms Drained.callerFrame
#print axioms Route.callerFrames
end Group
end Alias29.U2752.HT3.Launch
