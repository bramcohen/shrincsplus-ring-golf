import SignLogA5Front2752
import SignLogTraceReplay2752

/-! Recover all three sibling bounds on one prior. See SignLogActualSiblings2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached.Route (HeadTrail)
open Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {x : Paid} {a b d w u z : MachineState} {y : ℕ}

theorem Front.actualPrior (f : Front x d w y u z a b)
    (launch : Launch x d w) (ready : nextReady x d w .ht0 y u) :
    ∃ pr : PathWire.Prior x.p d z,
      pr.call2 = w ∧ pr.ring = z ∧ HeadTrail pr ∧
      ∀ l, PathWire.LowerSiblings x.p l (pr.pairs l) (pr.first l) := by
  obtain ⟨s0,z',prev,finalStep⟩ := ready
  obtain ⟨_,_,s1,_,_,two,one⟩ := prev
  obtain ⟨_,_,_,_,_,_,_,a2,_,h2,_,slots2,_,_⟩ := two
  obtain ⟨_,_,_,_,_,_,_,a1,_,h1,_,slots1,_,_⟩ := one
  obtain ⟨_,_,pre,_,_,_,_,a0,_,h0,_,slots0,_,_⟩ := finalStep
  have same : z' = z := by
    have p : Prefix image x.h ownerStop u z' 359 := pre
    exact congrArg Prod.fst ((p 0).symm.trans (f.pre 0))
  subst z'
  let pr : PathWire.Prior x.p d z :=
    ⟨w,s1,s0,z,launch.table,launch.top,launch.frame,a2,a1,a0,fun _ _ _ => rfl⟩
  refine ⟨pr,rfl,rfl,⟨h2,h1,h0,fun _ _ => rfl⟩,?_⟩
  intro l
  cases l with
  | ht2 => exact slots2
  | ht1 => exact slots1
  | ht0 => exact slots0

#print axioms Front.actualPrior
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
