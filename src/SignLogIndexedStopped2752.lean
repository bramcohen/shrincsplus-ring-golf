import SignFirstScan
import SignLogCapInstalled2752
import SignLogCapRestore2752
import SignLogExitLink2752
import SignLogPaid2752
import SignLogIndexedFuel2752
import SignLogCapBootFront2752
import SignLogStoppedLink2752
import SignLogTargetTail2752
import RunOutputFailure

/-! The concrete fixed-hash stopped indicator, conditional on local startup
and paid paths. See docs/reduction/SignLogIndexedCover2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open SignerLog (image sub)
open SignerLog.Scan (ExitLink Succeeds stopped_link)
open SignerLog.Scan.TargetStages (tailLoaded visit startup)
open Uniform2752.GiveUp.Phys.LogCapPrefix (capDriver gaveUpCap gaveUpCap_iff_stopped)
open Uniform2752.GiveUp.Phys (jobPhys)
open Uniform2752.Digest (Mark)
open SignLogCapPotential (stopped runCap)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def IndexedFront (sk : SecretKey) (m : Message) (tree : MachineState) (h : Hash)
    (mark : Mark) : Prop :=
  ∃ s, ExitLink image h (tailEntry sk m) s 4416150000 ∧
    ScanAt (tailEntry sk m) tree h mark [] 0 0 s

variable {sk : SecretKey} {m : Message} {tree : MachineState} {h : Hash} {mark : Mark}

theorem IndexedFront.of_ready
    (d : Ready (tailEntry sk m) tree h mark 0 0 (evalWithAnswerFn h (startup sk m)))
    (cost : frontSteps sk m h ≤ 4416150000) : IndexedFront sk m tree h mark := by
  obtain ⟨fs,scan⟩ := d
  have empty : fs = [] := List.length_eq_zero_iff.mp scan.length
  subst fs
  refine ⟨_,?_,scan⟩
  have link := stopped_link image h scanStop CYCLE_LIMIT (tailEntry sk m)
  rw [startup,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  exact link.weaken cost

theorem IndexedFront.of_boot
    (pc : bootStop (bootRun sk m h).1) (state : (bootRun sk m h).1.getReg .x2 = 0x18d0)
    (ix : (bootRun sk m h).1.getMem 0x18d0 = 0) (paid : (bootRun sk m h).1.getMem 0x18d8 = 0)
    (both : SignerLog.Scan.Both [] (bootRun sk m h).1)
    (d : Carry (tailEntry sk m) tree h mark (bootRun sk m h).1)
    (cost : (bootRun sk m h).2.steps + 33 ≤ 4416150000) :
    IndexedFront sk m tree h mark := by
  obtain ⟨fs,scan⟩ := boot_ready state ix paid both d
  have empty : fs = [] := List.length_eq_zero_iff.mp scan.length
  subst fs
  have link := stopped_link image h bootStop CYCLE_LIMIT (tailEntry sk m)
  exact ⟨_,(link.trans (ExitLink.steps (boot_steps pc state ix paid))).weaken cost,scan⟩

theorem IndexedFront.stops (front : IndexedFront sk m tree h mark)
    (paid : PaidProgress (tailEntry sk m) tree h mark (visit sk m))
    (miss : (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none) :
    stopped (capDriver (jobPhys mark (visit sk m)) m (tailEntry sk m)) 0 0 [] h = 1 := by
  obtain ⟨s,link,d⟩ := front
  unfold stopped
  split
  · rfl
  next no =>
    have ok : Issues (tailEntry sk m) h m mark (visit sk m)
        (SignLogCapPotential.N - 0) 0 0 [] := Bool.eq_false_iff.mpr no
    have done := issue_fuel (tailLoaded sk m) paid d ok
    have actual : Succeeds image h (tailEntry sk m) CYCLE_LIMIT := link.success done reserve_room
    exact ((sub.run_output_eq_none_iff h .sign (sk,m)).mp miss (actual CYCLE_LIMIT le_rfl)).elim

theorem IndexedFront.gives_up (front : IndexedFront sk m tree h mark)
    (paid : PaidProgress (tailEntry sk m) tree h mark (visit sk m))
    (miss : (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none) :
    gaveUpCap (jobPhys mark (visit sk m)) m (tailEntry sk m) h = true :=
  (gaveUpCap_iff_stopped _ _ _ _).mpr (front.stops paid miss)

#print axioms IndexedFront.of_ready
#print axioms IndexedFront.of_boot
#print axioms IndexedFront.stops
#print axioms IndexedFront.gives_up
end
end Alias29.U2752.LogCap
