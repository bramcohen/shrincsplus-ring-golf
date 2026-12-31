import Uniform2752NonceReturnShot

/-! Transport retained replies through two paid first shots and the paired field comparison. See NonceCount2752.md. -/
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

def ShotTransfer (s : Source V) (D : Finset Query) :=
  ∀ w v, s.Fits D w → s.Fits D v → ∀ m y z,
    evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some y →
    w.kept (w.place m y) →
    evalWithAnswerFn v.h (programs .sign (v.sk,m)) = some z →
    v.kept (v.place m z) →
    ∀ l : Receipt, l.At s v m (issuedKey v m z) z →
      ∀ x y : Paid, FirstTrial x v.sk m v.h s.pair l.x.a (v.place m z) →
        FirstTrial y w.sk m w.h s.pair l.x.a (v.place m z) →
        ∀ L : Reading (v.place m z), Shot x L → ∃ M : Reading (v.place m z), Shot y M

theorem transfersOfShots (tr : s.ShotTransfer D) : s.Transfers D := by
  intro w v left right m a z hw kw hv kv l pos win
  have hit := pos.picks
  have lt := left.2.2.2.1
  have rt := right.2.2.2.1
  obtain ⟨x,fx⟩ := makeShot rt hit m
  obtain ⟨y,fy⟩ := makeShot lt hit m
  obtain ⟨L,shot⟩ := (normalizedShot fx rt hit l.x.r).mpr win
  exact (normalizedShot fy lt hit l.x.r).mp
    (tr w v left right m a z hw kw hv kv l pos x y fx fy L shot)

theorem returnsOfShots (tr : s.ShotTransfer D) (fields : s.HeadAgreement D) :
    Salts (s.returns D) ∧ BytesAgree (s.returns D) :=
  ⟨saltsOfExclusion (exclusionOfTransfer (transfersOfShots tr)),bytesOfHeads fields⟩

#print axioms transfersOfShots
#print axioms returnsOfShots
end ReturnChoice.Source

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
