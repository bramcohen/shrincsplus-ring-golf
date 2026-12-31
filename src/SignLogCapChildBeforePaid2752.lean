import SignLogIndexedBoot2752
import SignLogCapChildNormInputs2752

/-! See docs/reduction/SignLogCapChildBeforePaid2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogCap.OwnerStart (Installation)
open Alias29.U2752.LogCap.OwnerPass (Prepared)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial room)
open Alias29.U2752.SignerLog.Scan.OfferWire (answer FieldsAt)
open Alias29.U2752.SignerLog.Scan.TargetStages
  (SearchStart Primed ownerStart readTarget RingFields)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.Digest (Place Mark)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
open Attached.Route (height)
open Alias29.Images.FieldTree renaming Node → TopNode
open Alias29.U2752.Top (root scanFull)
open Alias29.U2752.SignerLog.Scan.TargetStages (startup launch owner_startup)
open OracleComp
open Alias29.U2752.SignerLog.Scan.TargetStages (common)
open Uniform2752.Asked (calls)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {boot s t : MachineState} {mark : Mark} {g : Hash}
  {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {n : Nat}

variable {sk : SecretKey} {m : Message} {h : Hash} {pair : TopNode × TopNode}


variable {tree : MachineState}

/-- The four conclusions of BootProof.Returned.boot, before the paid clause. -/
def OwnerBoot (sk : SecretKey) (m : Message) (h : Hash) (pair : TopNode × TopNode)
    (tree : MachineState) : Prop :=
  LogCap.BootFrame (LogCap.tailEntry sk m) tree h pair (evalWithAnswerFn h (LogCap.bothRun sk m)).1 ∧
    (evalWithAnswerFn h (LogCap.bothRun sk m)).2.steps + 33 ≤ 4416150000 ∧
    (∀ q ∈ Uniform2752.Asked.calls h (LogCap.bothRun sk m), SignerLog.Scan.TargetStages.common q) ∧
    LogCap.BootSpan (LogCap.tailEntry sk m) (evalWithAnswerFn h (LogCap.bothRun sk m)).1

theorem OwnerBoot.inputs (before : OwnerBoot sk m h pair tree)
    (top : evalWithAnswerFn h (root scanFull sk) = some pair)
    (pick : Uniform2752.Digest.pick (Signer.TopTokens.mark pair) a = some p)
    (sa : Salt) (target : Nat) :
    Signer.HalfDecode.Table (evalWithAnswerFn h (launch sk m)) ∧
    Primed p a sa ((ownerStart (evalWithAnswerFn h (launch sk m)) sa a p target).setPC 0x69cc) := by
  obtain ⟨frame,budget,safe,span⟩ := before
  have start := (frame.front budget safe span top).2
  rw [start.launch_eq.1]
  refine ⟨?_,((owner_startup frame budget span).primed sa target pick).2⟩
  have limit := budget.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  rw [LogCap.startup_eq_first frame.pc limit frame.state frame.counter frame.paid]
  have tab : Signer.HalfDecode.Table (evalWithAnswerFn h (LogCap.bothRun sk m)).1 := frame.counts.1
  exact tab.preserve fun x cell => LogCap.first_mem _ _ (.inr (by have := cell.bounds; omega))

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
