import SignLogCapChildRingRecords2752
import SignLogRingCopy2752

/-! See docs/reduction/SignLogCapChildRingBounds2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000

variable {s t u v : MachineState} {i j k d n b : Nat}

open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)

theorem saving (h : Hash) (hp : s.pc = pc 203) (r : Site d j i n s) (hi : i < width d j) :
    Charge h s (save.res.toState s) 0 6 ∧
    (save.res.toState s).pc = (if i+1 < width d j then pc 91 else pc 209) ∧
    Site d j (i+1) n (save.res.toState s) ∧ Frame s (save.res.toState s) ∧
    Preserved s (save.res.toState s) := by
  have bound := width_max d j
  have room : Room (s.getReg .x20) := by
    rw [r.dst,show buffer j + 32*i = buffer j + i*2^5 by omega,← w_add,← w_shl]
    exact (buffer_ok j).room (by omega)
  have a := symRun_sound save (here 203 6 (by decide)) s hp (by
    simp only [Result.obligs,save.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' first | apply And.intro | exact room.valid _ (by decide) (by decide))
  obtain ⟨t,run,pt,site,frame,_⟩ := commit hp r hi
  have endAt : t = save.res.toState s := Row2.LogCharge.same_end run a
  subst t
  refine ⟨Charge.steps h run (by rw [hp];decide) (by rw [hp];decide) (by decide),pt,site,frame,?_⟩
  apply offRecords
  intro z _ hz
  apply memEval_frame
  simp only [save.res,List.mem_cons,List.not_mem_nil,or_false]
  rintro x (rfl|rfl|rfl) <;> rintro rfl <;>
    simp only [Addr.eval,E.eval,r.dst,BitVec.toNat_add,w,BitVec.toNat_ofNat,buffer] at hz <;>
    split at hz <;> omega

end Alias29.U2752.Signer.Scan.RingRows.RecordBound
