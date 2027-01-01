import SignLogA5Retry2752

/-! The banked driver starts at the evaluated startup. See SignLogA5Fuel2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open Signer.TopTokens (mark)
open SignerLog (sub image)
open SignerLog.Scan (ExitLink Succeeds stopped_link logInv_nil)
open SignerLog.Scan.TargetStages (startup Started visit tailLoaded owner_startup)
open SignerLog.Scan.TargetStages.Retry.A5 (ScanB selected)
open Uniform2752.GiveUp.Phys (jobPhys)
open Uniform2752.GiveUp.Phys.LogCapPrefix (capDriver gaveUpCap gaveUpCap_iff_stopped)
open SignLogCapPotential (stopped)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

variable {sk : SecretKey} {m : Message} {h : Hash} {tree : MachineState} {p : Node × Node}

theorem BootProof.Returned.initialB (ret : BootProof.Returned sk m h p tree)
    (pair : evalWithAnswerFn h (root scanFull sk) = some p) :
    ∃ s, ExitLink image h (tailEntry sk m) s 4416150000 ∧
      ScanB (tailEntry sk m) tree h (mark p) [] 0 0 s ∧
      PaidProgressB (tailEntry sk m) tree h (mark p) (visit sk m) := by
  obtain ⟨d,room,safe,span⟩ := ret.boot
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  obtain ⟨same,ticks⟩ := boot_before_scan d.pc (by omega)
  have frame : BootFrame (tailEntry sk m) tree h p (bootRun sk m h).1 := by rw [same]; exact d
  obtain ⟨l,r⟩ := Top.root_small h sk pair
  have pads : PadZero (bootRun sk m h).1 := by rw [same]; exact span.pads
  have carry : Carry (tailEntry sk m) tree h (mark p) (bootRun sk m h).1 :=
    ⟨frame.saved,frame.table,frame.tokens.tokens,frame.path,frame.high,frame.seed,frame.counts,
      ⟨p,⟨rfl,frame.identity⟩,frame.tokens,Top.quotient_lt l,Top.quotient_lt r⟩,pads⟩
  obtain ⟨⟨fs,scan⟩,steps,trace⟩ := boot_front d.pc limit frame.state frame.counter frame.paid
    ⟨frame.bitmap,logInv_nil frame.log⟩ carry
  have empty : fs = [] := List.length_eq_zero_iff.mp scan.length
  subst fs
  have start : Started sk m h (evalWithAnswerFn h (startup sk m)) :=
    ⟨by rw [trace]; exact safe,rfl⟩
  have body := SignerLog.Scan.TargetStages.Retry.A5.selected sk m h p tree pair ret (owner_startup d room span) start
  refine ⟨_,?_,⟨scan,?_⟩,paidOfSelectedB body start⟩
  · have cost : frontSteps sk m h ≤ 4416150000 := by rw [steps,ticks]; exact room
    have link := stopped_link image h scanStop CYCLE_LIMIT (tailEntry sk m)
    rw [startup,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    exact link.weaken cost
  · rw [startup_eq_first d.pc limit d.state d.counter d.paid]
    apply (BootProof.banksAtBoot d.pc).1.move
    apply Alias29.U2752.Retained.Kept.of_frame
    intro q hq
    unfold Alias29.U2752.Retained.Bank at hq
    exact first_mem _ q (by omega)

theorem BootProof.Returned.stops (ret : BootProof.Returned sk m h p tree)
    (pair : evalWithAnswerFn h (root scanFull sk) = some p)
    (miss : (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none) :
    stopped (capDriver (jobPhys (mark p) (visit sk m)) m (tailEntry sk m)) 0 0 [] h = 1 := by
  obtain ⟨s,link,d,paid⟩ := ret.initialB pair
  unfold stopped
  split
  · rfl
  next no =>
    have ok : Issues (tailEntry sk m) h m (mark p) (visit sk m)
        (SignLogCapPotential.N - 0) 0 0 [] := Bool.eq_false_iff.mpr no
    have done := issueFuelB (tailLoaded sk m) paid d ok
    have actual : Succeeds image h (tailEntry sk m) CYCLE_LIMIT := link.success done reserve_room
    exact ((sub.run_output_eq_none_iff h .sign (sk,m)).mp miss (actual CYCLE_LIMIT le_rfl)).elim

theorem BootProof.Returned.cover (ret : BootProof.Returned sk m h p tree)
    (pair : evalWithAnswerFn h (root scanFull sk) = some p)
    (miss : (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none) :
    gaveUpCap (jobPhys (mark p) (visit sk m)) m (tailEntry sk m) h = true :=
  (gaveUpCap_iff_stopped _ _ _ _).mpr (ret.stops pair miss)

#print axioms BootProof.Returned.initialB
#print axioms BootProof.Returned.stops
#print axioms BootProof.Returned.cover
end Alias29.U2752.LogCap
