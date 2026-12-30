import SignLogCapLowerBounds2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (seekPC)
open TopSeek (loc incWord stateAddr)
open TopSeek.Deep (matchAt Changed)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {j k step r : ℕ} {s : MachineState}

theorem Bounds.debit (a : Bounds l j k step r s) (pc : s.pc = loc (seekPC l) 24) :
    ∃ t v, Steps SignerLog.image s (18+4*v) (18+4*v) t ∧
      r+v ≤ width step ∧ start step+r+v ≤ start (step+1) ∧
      start (step+1) ≤ capacity l j ^ 2 ∧
      ((start step+r+v = start (step+1) ∧ t.pc = seekPC l ∧ Changed s t (incWord s)) ∨
        (0 < v ∧ t.pc = loc (seekPC l) (matchAt l) ∧
          Changed s t (replaceWord32 (s.getMem (stateAddr s)) 1
            ((record l j (r+v)).truncate 32)) ∧
          live l j (width step) (record l j (r+v-1)) ∧
          t.getReg .x17 = (if s.getReg .x14 != 0 then record l j (r+v-1)
            else record l k (step/2)) ∧
          t.getReg .x18 = (if s.getReg .x14 != 0 then record l k (step/2)
            else record l j (r+v-1)))) := by
  obtain ⟨t,v,run,cap,last⟩ := TopSeek.Deep.row pc a.ready
  have le := a.le
  have bound : r+v ≤ width step := by omega
  obtain ⟨first,second⟩ := partners a.ht bound
  refine ⟨t,v,run,bound,by rw [Nat.add_assoc]; exact first,second,?_⟩
  rcases last with ⟨eq,here,w⟩|⟨i,hi,eq,here,w,x,y⟩
  · left
    refine ⟨?_,here,w⟩
    rw [advance]
    unfold width at le eq
    omega
  · rw [a.position] at w
    rw [a.position,a.current,show r+i = r+v-1 by omega] at x y
    exact .inr ⟨by omega,here,w,⟨r+v-1,by omega,rfl⟩,x,y⟩

#print axioms Bounds.debit
end Alias29.U2752.LogHeap.Meter
