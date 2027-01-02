import R9aPaymentChain2752
import R3uReturn2752

/-! See ReaderPaidSearchReturn2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Uniform2752.Reuse.Mask.LogRows (extend_zero)
open Issue (Endpoint treeRun)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {x : Paid} {l : Layer} {d w u s t : MachineState}

theorem Search.one_of_tree (r : Search x d w l (input x l) u s t)
    (hit : (treeRun x.h u l).1.pc = successPC l) : t.getReg .x10 = 1 := by
  by_cases ok : (result x l).2.1 = true
  · exact r.tag.mp ok
  have zero := r.compare.2 (mt (flag x l).mpr ok)
  obtain ⟨j,pre,budget⟩ := r.entry.pre
  obtain ⟨i,path,limit⟩ := r.path
  obtain ⟨z,tail,miss⟩ := extend_zero path r.report.back zero
  have last : Endpoint image (stop l) z := Or.inl (Or.inr (Or.inl miss))
  have cap : allowance l + 4 ≤ CYCLE_LIMIT := by cases l <;> decide +kernel
  have room : j + (i + 4) ≤ CYCLE_LIMIT := by omega
  have eq := (pre.trans tail).finish last room
  have pc : (treeRun x.h u l).1.pc = missPC l := by
    change (Issue.observe image x.h (stop l) CYCLE_LIMIT u).1.pc = missPC l
    rw [eq]
    exact miss
  rw [hit] at pc
  cases l <;> exact absurd pc (by decide)

theorem Search.handoff_of_tree (r : Search x d w l (input x l) u s t)
    (hit : (treeRun x.h u l).1.pc = successPC l) :
    ∃ z, HandedAt x d w l (input x l) u s t (result x l).2.2 (treeRun x.h u l).1 z :=
  r.carry (r.tag.mpr (r.one_of_tree hit))

#print axioms Search.one_of_tree
#print axioms Search.handoff_of_tree
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
