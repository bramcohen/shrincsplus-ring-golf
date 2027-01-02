import SignLogA5Front2752
import SignLogA5TopTarget2752
import SignLogA5Credit2752

/-! Both initial owner count tables and callback budgets.
See SignLogA5OwnerCounters2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap (HasCounts)
open Alias29.U2752.LogCap.OwnerPass (slots pad credit)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

theorem FreshCounters.amount {s : MachineState} (c : FreshCounters s) :
    slots s = 1150000 ∧ pad s = 0 ∧ credit s = 158869778 := by
  rw [credit,slots,pad,c.1,c.2]
  decide

theorem modelTable (x : Paid) (y : ℕ) : HasCounts (model x y) := by
  apply allCounts.preserve x.hasCounts
  intro q hq
  have bound := hq.bounds
  have mem : (install (decode (pay x.v x.r x.a x.p)) y
      (Attached.Route.cursor x.p .ht0 + Attached.Route.depth x.p .ht0)
      (Attached.afterReveal .ht0)).getMem q = (decode (pay x.v x.r x.a x.p)).getMem q := by
    simp only [install,MachineState.getMem_setPC,MachineState.writeWords]
    iterate 3 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd bound (by decide))]
  refine mem.trans ((Stores.attached_frame' (t := pay x.v x.r x.a x.p) rfl rfl
    (paid_decode x.v x.r x.a x.p).1 q ?_).trans ?_)
  · refine ⟨by unfold Alias29.Images.Fields.Outside; omega,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (e|e|e|e|e|e|e|e|e) <;> rw [e] at bound <;> exact absurd bound (by decide)
  · simp only [pay,MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.writeWords]
    iterate 6 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd bound (by decide))]

theorem Front.tables {x : Paid} {d w u s a b : MachineState} {y : ℕ}
    (f : Front x d w y u s a b) : HasCounts a ∧ HasCounts b := by
  refine ⟨counts _ _ f.table f.counts,allCounts.preserve (modelTable x y) ?_⟩
  intro q hq
  have := hq.bounds
  exact f.pair.second.storage q (.inl (.inl (.inl (by omega))))

#print axioms FreshCounters.amount
#print axioms modelTable
#print axioms Front.tables
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
