import SignLogA5ReachCases2752

/-! Install the diagonal in the actual paid scan. See A5Reach2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open Signer.TopTokens (mark)
open SignerLog (image sub)
open SignerLog.Scan.TargetStages (owner_startup)
open SignerLog.Scan.TargetStages.Retry.A5 (Paid)
open SignerLog.Scan.TargetStages.Retry.A5.Live.Physical (Remaining checkpoints frame start)
open SignerLog.Scan.TargetStages.RowWindow (Charge)
open Signer.Scan.Attached.Route (height Ring)
open SignerLog.CapIssue (SelectedCheck packetKey Statement issue_from_return)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

def LocalTurns : Prop :=
  ∀ (x : Paid) (d R a : MachineState), Steps image x.t 310 424 d →
    Ring extra x.old d x.p x.n x.k R → Tables R → Charge x.h R a 807293 32881286 →
    FirstSeek x.p R a → frame x a → Remaining x (height x.p) a

theorem LocalTurns.physical (steps : LocalTurns) {sk : SecretKey} {m : Message}
    {h : Hash} {p : Node × Node} {tree : MachineState}
    (pair : evalWithAnswerFn h (root scanFull sk) = some p) (atR : AtReturn sk m h p tree)
    (i j : ℕ) : PhysicalSeek (tailEntry sk m) tree h (mark p) i j := by
  intro fs old t d q R a scan sel pay decode ring tab install first carry
  obtain ⟨boot,room,_,span⟩ := atR.ret.boot
  have beginAtScan := atR.start
  rw [atScan_eq] at beginAtScan
  let x : Paid := ⟨sk,m,h,p,tree,fs,i,j,old,t,q,pair,atR.ret,
    owner_startup boot room span,beginAtScan,scan,sel,pay⟩
  have casesAt := steps x d R a decode ring tab install first carry
  exact ⟨checkpoints x (height x.p) a,start (x := x) first ring carry,casesAt.localSeek rfl⟩

theorem LocalTurns.issue (steps : LocalTurns) {b : Keygen.Budget}
    (run : ∀ sk, Keygen.Local sub b KeygenTie.plan sk) (fits : b.bound < CYCLE_LIMIT)
    (accept : ∀ sk m h p, evalWithAnswerFn h (root scanFull sk) = some p →
      ∀ tree, AtReturn sk m h p tree →
        SelectedCheck (tailEntry sk m) tree h (mark p) m (packetKey h p)) : Statement := by
  refine issue_from_return run fits ?_
  intro sk m h p pair tree ret
  exact physicalContinuations (steps.physical pair ret) (accept sk m h p pair tree ret)

#print axioms LocalTurns.physical
#print axioms LocalTurns.issue
end Alias29.U2752.LogCap
