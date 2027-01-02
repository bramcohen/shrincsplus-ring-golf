import SignLogRetainedStop2752
import SignLogRetainedSelectedPaths2752
import SignLogRetainedDispatch2752
import SignLogCapIssueCaller2752

/-! See AltStoppedBankedConsumers2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.CapIssue
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree (Node)
open Alias29.Contest
open Alias29.U2752.LogCap
open Signer.IssueWire (wire accepts)
open SignerLog.History (im)
open Signer.TopTokens (mark)
open SignerLog.Scan.TargetStages (OwnerStartup startup Started tailLoaded)
open SignerLog.Scan.TargetStages.Retry
open Uniform2752.Loop (nonce_index)
attribute [local irreducible] SaltWire.index SaltWire.hide

def PaidIssue : Prop :=
  ∀ {x : A5.Paid}, A5.PaidKept x →
    Issued.Path x.h image True (fun s =>
      KeptReady x.entry x.tree x.h (mark x.roots) (x.i+1) (x.j+1) s ∨
      HaltResult x.entry x.h x.m (packetKey x.h x.roots) x.n s) x.t

def readyKept (z tree : MachineState) (h : Hash) (tag : Uniform2752.Digest.Mark)
    (n k : ℕ) : MachineState → Prop :=
  KeptReady z tree h tag (2^25-n) (15-k)

variable {sk : SecretKey} {m : Message} {h : Hash} {p : Node × Node} {tree : MachineState}

theorem loopKeptOfPath (paidIssue : PaidIssue) (ret : BootProof.Returned sk m h p tree)
    (pair : evalWithAnswerFn h (Alias29.U2752.Top.root Alias29.U2752.Top.scanFull sk) = some p)
    (front : OwnerStartup sk m h) (start : Started sk m h (evalWithAnswerFn h (startup sk m))) :
    Issued.Loop sub wire h (Issued.SplitSalt.ask m) (accepts h m (packetKey h p))
      (readyKept (tailEntry sk m) tree h (mark p)) (2^25) 15 := by
  have loaded : Uniform2752.Loop.Loaded (tailEntry sk m) m := tailLoaded sk m
  constructor
  · rintro n _ k _ done u ⟨fs,d⟩
    have live := d.1.live
    unfold Active at live
    omega
  rintro n hn k hk s ⟨fs,d⟩
  let i := 2^25-(n+1)
  let j := 15-(k+1)
  have eq : Issued.SplitSalt.ask m (salt (tailEntry sk m) h n) =
      SaltWire.index (tailEntry sk m) h i :=
    nonce_index loaded (by decide : 2^25 ≤ 2^64) h n hn
  have q := LogCap.call d.1
  refine .steps q.prep (.next ⟨salt (tailEntry sk m) h n, ?_, ?_⟩)
  · rw [eq]
    exact q.atHash
  rw [eq]
  obtain ⟨r,c,u,run,bound,out⟩ := dispatchKept d
  refine .steps run ?_
  rcases out with (again | closed) | ⟨place,sel,pay⟩
  · rw [show 2^25-(n+1)+1 = 2^25-n by omega] at again
    exact .next (.inl again)
  · exact rejectPath closed.2
  · let x : A5.Paid := ⟨sk,m,h,p,tree,fs,i,j,s,u,place,pair,ret,front,start,d.1,sel,pay⟩
    have kept : A5.PaidKept x := ⟨d.2⟩
    refine (paidIssue kept).bind ?_
    rintro v (again | ⟨halt,result⟩)
    · change KeptReady (tailEntry sk m) tree h (mark p) (i+1) (j+1) v at again
      rw [show i+1 = 2^25-n by unfold i; omega,show j+1 = 15-k by unfold j; omega] at again
      exact .next (.inr (.inl again))
    · change Result (tailEntry sk m) h m (packetKey h p) x.n
        (readOutput sub.sizes sub.layout .sign v) at result
      have xn : x.n = n := by change 2^25-(i+1) = n; unfold i; omega
      rw [xn] at result
      exact .next (.inr (.inr (output halt result.salt_eq
        (suffix_of_salt hn loaded result.salt_eq result.2))))

theorem signingOfReturnedOfPath (paidIssue : PaidIssue) (ret : BootProof.Returned sk m h p tree)
    (pair : evalWithAnswerFn h (Alias29.U2752.Top.root Alias29.U2752.Top.scanFull sk) = some p) :
    Issued.Signing sub wire h sk m (Issued.SplitSalt.ask m) (accepts h m (packetKey h p))
      (2^25) 15 := by
  obtain ⟨front,start,scan⟩ := ret.initialIssue pair
  refine ⟨_,?_,loopKeptOfPath paidIssue ret pair front start⟩
  have past : Arrived (tailEntry sk m) h (evalWithAnswerFn h (startup sk m)) := by
    rw [startup,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    exact stopped image h (fun s => s.pc = 0x1238) CYCLE_LIMIT (tailEntry sk m)
  apply past.continueWith
  exact .next ⟨[],scan⟩

#print axioms loopKeptOfPath
#print axioms signingOfReturnedOfPath
end Alias29.U2752.SignerLog.CapIssue
end
