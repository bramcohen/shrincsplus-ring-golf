import SignLogCapProjection2752
import SignLogIssueStages2752
import SignLogRowReached2752

/-! See docs/reduction/SignLogCapChildTarget2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.KeygenPath (queryTrace)
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route (Request)
open Uniform2752.SignRows (AddressStages)
open Uniform2752.Reuse.Mask (Addr)
open Uniform2752.Digest (Place)
open Uniform2752.Asked (projected restrict_eval)
open Uniform2752.GiveUp.LogRows (Reached)
open Uniform2752.CountScreen (newCT)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000

variable {sk : SecretKey} {m : Message} {h ref : Hash} {p : Place}
    {sa : Salt} {a : BitVec 256} {v s old dec : MachineState} {n k cap target : Nat}

theorem carriedLeaf {L : Type} (u : Addr) (f : L → Place) (z y : L) (l : Layer)
    (target : ℕ) (sk : SecretKey) (m : Message) (h : Hash)
    (cover : ∀ q ∈ queryTrace (projected (permitted u) h)
        (run (evalWithAnswerFn h (launch sk m)) l target (f y)),
      q ∈ queryTrace (projected (permitted u) h)
        (run (evalWithAnswerFn h (launch sk m)) l target (f z))) :
    (evalWithAnswerFn h (AddressStages.selectLeaf
      (segment sk m u (fun v => fromLeaf (fun x => run v l target (f x)) z l)) y)).2.2 =
      readTarget (evalWithAnswerFn (projected (permitted u) h)
        (run (evalWithAnswerFn h (launch sk m)) l target (f y))).1 := by
  have eq := leaf_eval (fun x => run (evalWithAnswerFn h (launch sk m)) l target (f x))
    z y l (projected (permitted u) h) (Issue.trace_subset _ cover)
  simp only [AddressStages.select_eval,segment,evalWithAnswerFn_bind,restrict_eval] at eq ⊢
  exact congrArg (fun t => t.2.2) eq

theorem ownerBasePC (reach : Uniform2752.GiveUp.LogRows.Reached 0 p (S sk m sa a) ref) :
    (evalWithAnswerFn (rowHash p .ht0 ref)
      (run (evalWithAnswerFn ref (launch sk m)) .ht0
        (rowTarget sk m sa a ref p .ht0) (0,p.2))).1.pc = successPC .ht0 := by
  have eq := (flag (.branch p.2) (fun x => (x,p.2)) 0 p.1 .ht0
    ((S sk m sa a).r2 ref p).2.2 sk m ref).symm.trans (reach.first (by decide))
  exact of_decide_eq_true eq

end
end Alias29.U2752.SignerLog.Scan.TargetStages
