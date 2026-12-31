import Uniform2752NonceReturnBytes

/-! Exclude a reached physical blocker using only its single successful target. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)


open Finset
open _root_.Alias29.U2754.Images (request unpackCoefficients install RawTable select gather read_installed)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling

open _root_.Alias29.Contest.SaltWire (Salt)
open ReaderService (TicketRow)
open TicketRow (Key Table)

namespace ReturnChoice.Source
open _root_.Alias29.Contest.SaltWire (index)
open _root_.Alias29.U2752.LogCap (tailEntry saltAt answer)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open BankHistory (picked Blocked Winner issuedWinner)
variable {V : Type} {D : Finset Query} {s : Source V} {w v : Trial Empty}
  {m : Message} {z : Signature size}

open RiscvZkvm.Rv64
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Paid ReturnedOffer Front Launch Held Retained KeptHead)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer (from_result)
open _root_.Alias29.U2752.LogCap.BootProof (physicalBootGoal)
open _root_.Alias29.U2752.Verifier.Descriptors (profileIndex)
open _root_.Alias29.U2752.Signer.Scan.OwnerFinish (Reads)

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open _root_.Alias29.U2752.SignerLog.Scan (failedStage)
open _root_.Alias29.U2752.SignerLog.Reader.Replay (Witness planOfRetained planOfRetained_failed)
open Uniform2752.GiveUp.Phys (selectPhys_some)
open Uniform2752.Digest (pick)

theorem notBlocked {p : P} {b : Node × Node} {sa : Salt} {a : BitVec 256}
    (sel : pick (mark b) a = some p)
    (win : evalWithAnswerFn w.h (visit w.sk m sa a p) = Sum.inr ()) :
    ¬ Blocked w m b p := by
  rintro ⟨x,row,t,sk,h,em,roots,_,_,bad,addr⟩
  let keep : P → Bool := fun u => decide (u = p)
  have live : ∀ u, keep u = true → ∃ y, Witness x.sk x.m (mark x.roots) x.h u y := by
    intro u yes
    have eq : u = p := of_decide_eq_true yes
    subst u
    rw [sk,em,roots,h]
    exact ⟨(sa,a),sel,win⟩
  let plan := planOfRetained x.top x.returned live (fun _ => x.a) (fun _ => x.r)
  have hit : pick (mark x.roots) x.a = some x.p := (selectPhys_some x.selected).1
  have fail : plan.failed 0 (failedStage row) :=
    (planOfRetained_failed x.top x.returned live (fun _ => x.a) (fun _ => x.r)
      0 (failedStage row)).mpr ⟨x.p,hit,bad⟩
  have off : keep p = false := plan.excludes 0 x.p (failedStage row) hit fail p addr
  simp [keep] at off

theorem Receipt.At.picks {l : Receipt} {q : Key} (a : l.At s w m q z) :
    pick (mark s.pair) l.x.a = some (w.place m z) := by
  rw [← a.roots,← a.place]
  exact (selectPhys_some l.x.selected).1

theorem Receipt.At.won {l : Receipt} {q : Key} (a : l.At s w m q z) :
    evalWithAnswerFn w.h (visit w.sk m l.x.r l.x.a (w.place m z)) = Sum.inr () := by
  have win := l.offer.visitSuccess
  rw [a.hash,a.sk,a.message,a.place] at win
  exact win

theorem selfExclusion (fit : s.Fits D w)
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z) :
    ¬ Blocked w m s.pair (w.place m z) := by
  obtain ⟨l,a⟩ := receiptOf fit out
  exact notBlocked a.picks a.won

#print axioms notBlocked
#print axioms Receipt.At.picks
#print axioms Receipt.At.won
#print axioms selfExclusion
end ReturnChoice.Source

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
