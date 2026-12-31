import SignLogA5Edge2752
import SignLogA5Fuel2752
import SignLogA5Retry2752
import SignLogA5Stopped2752
import SignLogRetainedBankSelected2752
import SignLogRetainedTopTip2752
import SignLogRetainedColumns2752

/-! See SignLogRetainedBankFrom2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open PathWire (profile topCount)
open Uniform2752.Digest (Place layout)
open Verifier.Descriptors (profileIndex)
open Verifier.Reference.Selected (leafWord)
open Verifier.PathBudget (width start repeats leafIndex treeKind shallow cutoff)
open SignerLog.HT3Walk (WalkCopy savedValue savedHeader savedTag)
open SignerLog.HT3Clear (TopStart)
variable {x : Paid} {d w z s i a t : MachineState} {r : Retained x d w z s i}
  {p : Place} {K : Fin 4} {m j : Nat}

open Alias29.U2752.LogHeap.Logical.Traverse (stepDirection)
open Alias29.U2752.LogCap.BootProof (FirstSeek)
open Attached.Route.HeadTrail (labels)

open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog.HT3Walk (SlotEq StaticCopy frame TopOrigin savedTipValue)
open Signer.SaveTop (source)
open Verifier.Reference.Selected (tipPacket)
open Verifier.Leaf (Packet)
open Attached.Route.HeadTrail (nonces)
variable {f k : Nat} {q : Word} {v u : MachineState} {P : Packet}

theorem TopRun.output (run : TopRun x d a t) (bound : f < 412) :
    Signer.HT3Coeff.Output a f (Signer.HT3Coeff.idealLeaf x.h (x.sk.extractLsb' 128 128) f) := by
  obtain ⟨s,b,done,kept,saved⟩ := run.boot.builder
  exact (Signer.HT3Coeff.returned done bound).keep (k := 412)
    ⟨kept,fun q lo hi => saved q lo (by omega)⟩ bound le_rfl

theorem TopRun.callback (run : TopRun x d a t) (paid : PaidKept x) (head : KeptHead r) :
    Alias29.U2752.Retained.Kept a r.pr.two.first :=
  run.kept.trans (paid.bankFrom.kept.trans head.stages.two.bankFrom.kept)

theorem TopRun.marks (run : TopRun x d a t) (paid : PaidKept x) (head : KeptHead r)
    (hj : j < 22) (wk : k < Top.width j) :
    Signer.HT3Disclose.Stored r.pr.two.first (LeafMark.index x.p.2.2.2.val j k)
      (((Signer.HT3Coeff.idealLeaf x.h (x.sk.extractLsb' 128 128) x.p.2.2.2.val).getD j []).getD k 0) := by
  have hf := x.p.2.2.2.isLt
  have lt : k < 43 := by unfold Top.width at wk; split at wk <;> omega
  rw [Signer.HT3Disclose.stored_iff,run.callback paid head _ (by unfold LeafMark.index; omega)]
  exact Signer.HT3Disclose.stored_iff.mp ((run.output hf).bank j hj k wk)

#print axioms TopRun.output
#print axioms TopRun.callback
#print axioms TopRun.marks
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
