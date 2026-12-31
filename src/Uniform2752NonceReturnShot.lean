import Uniform2752NonceReturnTransfer
import ReaderPhysicalTrial2752
import SignLogTargetTape2752

/-! Equate physical supplier shots and successful visits at every salt. See NonceCount2752.md. -/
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

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (off_agree visit_off)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (FirstTrial firstHash firstHash_off hasOffer_iff firstPaid)
open _root_.Alias29.U2752.SignerLog.Reader.Replay (retainedIndexed)
open _root_.Alias29.U2752.LogCap.BootProof (topAgreement)
open Count (Shot Reading shot_iff)
variable {sk : SecretKey} {h : Hash} {p : P} {b : Node × Node} {a d : BitVec 256}

theorem changeInput (top : evalWithAnswerFn h (Top.root Top.scanFull sk) = some b)
    (hit : pick (mark b) a = some p) (next : pick (mark b) d = some p)
    {sa : Salt} (sb : Salt) (win : evalWithAnswerFn h (visit sk m sa a p) = Sum.inr ()) :
    evalWithAnswerFn h (visit sk m sb d p) = Sum.inr () := by
  obtain ⟨tree,boot⟩ := (topAgreement sk m h b top).returned
  let keep : P → Bool := fun u => decide (u = p)
  have live : ∀ u, keep u = true → ∃ y, Witness sk m (mark b) h u y := by
    intro u yes
    have eq : u = p := of_decide_eq_true yes
    subst u
    exact ⟨(sa,a),hit,win⟩
  have rows := retainedIndexed top boot live (fun _ => d) (fun _ => sb) (fun _ => True)
  exact (rows.tested 0 trivial next (show keep p = true by simp [keep])).2

theorem normalizedShot {x : Paid} (trial : FirstTrial x sk m h b a p)
    (top : evalWithAnswerFn h (Top.root Top.scanFull sk) = some b)
    (hit : pick (mark b) a = some p) (sa : Salt) :
    (∃ L : Reading p, Shot x L) ↔ evalWithAnswerFn h (visit sk m sa a p) = Sum.inr () := by
  rw [← shot_iff trial.place,hasOffer_iff trial.bank,trial.key,trial.msg,trial.hash,
    trial.digest,trial.place]
  have eq := (off_agree h (firstHash sk m h a) (fun _ ok => firstHash_off ok)
    (visit_off sk m x.r a p)).1
  rw [eq]
  exact ⟨changeInput top hit hit sa,changeInput top hit hit x.r⟩

theorem makeShot (top : evalWithAnswerFn h (Top.root Top.scanFull sk) = some b)
    (hit : pick (mark b) a = some p) (m : Message) :
    ∃ x : Paid, FirstTrial x sk m h b a p := by
  obtain ⟨x,k,e,g,r,i,j,f,l,u,bank⟩ := firstPaid m top hit
  exact ⟨x,k,e,g,r,i,j,f,l,u,bank⟩

#print axioms changeInput
#print axioms normalizedShot
#print axioms makeShot
end ReturnChoice.Source

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
