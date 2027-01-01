import SignLogLowerReturnDone2752

/-! Counted lower stages at the incoming states, retaining the retry bank.
See SignLogA5LowerBody2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Alias29.U2752.LogCap (HasCounts)
open Alias29.U2752.LogHeap.Logical.Traverse (judgeIndex)
open Issue (treeRun)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

theorem lowerBodyBank {x : Paid} {d w u : MachineState} {l : Layer} {y : ℕ}
    (launch : Launch x d w) (inc : incoming x d w l y u) :
    finished x.h (stop l) (addr (judgeIndex l) x.p) (start x.v (baseAt x.p l) y l) ∧
    Compare x.h x.v u l y (baseAt x.p l) (chosenAt x.p l)
      (nextReady x d w l) (allowance l) ∧ HasCounts (treeRun x.h u l).1 ∧
      BankFrom x.old (treeRun x.h u l).1 := by
  obtain ⟨s,entry⟩ := entryOfIncoming launch inc
  exact lowerBodyFromReport entry (entryProduct launch entry)

def lowerBodyGoal : Prop :=
  ∀ (x : Paid) (d w : MachineState), Launch x d w →
    ∀ l y u, incoming x d w l y u →
      finished x.h (stop l) (addr (judgeIndex l) x.p)
        (start x.v (baseAt x.p l) y l) ∧
      Compare x.h x.v u l y (baseAt x.p l) (chosenAt x.p l)
        (nextReady x d w l) (allowance l) ∧
      HasCounts (treeRun x.h u l).1

theorem lowerBody : lowerBodyGoal := by
  intro x d w launch l y u inc
  obtain ⟨allowed,matchRun,counts,_⟩ := lowerBodyBank launch inc
  exact ⟨allowed,matchRun,counts⟩

#print axioms lowerBodyBank
#print axioms lowerBody
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
