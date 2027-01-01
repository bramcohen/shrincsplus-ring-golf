import Uniform2752NonceReturnRelation
import ReaderPhysicalSuccess2752

/-! Recover one retained head with the issued ticket and the actual terminal bytes. See NonceCount2752.md. -/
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

structure Receipt where
  x : Paid
  d : MachineState
  mid : MachineState
  u : MachineState
  z₀ : MachineState
  a : MachineState
  b : MachineState
  v : MachineState
  i : MachineState
  right : MachineState
  y : ℕ
  r : Retained x d mid z₀ v i
  reached : Arrived x.entry x.h x.t
  offer : ReturnedOffer x v i
  head : KeptHead r
  front : Front x d mid y u z₀ a b
  launch : Launch x d mid
  held : Held a b v right

structure Receipt.At (l : Receipt) (s : Source V) (w : Trial Empty)
    (m : Message) (q : Key) (z : Signature size) : Prop where
  sk : l.x.sk = w.sk
  hash : l.x.h = w.h
  message : l.x.m = m
  roots : l.x.roots = s.pair
  place : l.x.p = w.place m z
  salt : l.x.r = q.1
  word : l.x.a.toFin = q.2
  bytes : l.r.payload = some z

theorem receiptOf (fit : s.Fits D w)
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z) :
    ∃ l : Receipt, l.At s w m (issuedKey w m z) z := by
  obtain ⟨j,hj,salt,_,_,x,v,i,sk,h,em,roots,idx,pos,here,offer⟩ := winnerOf fit out
  obtain ⟨d,g,u,z₀,a,b,right,y,r,head,front,launch,held⟩ := offer.keptHead
  obtain ⟨T,_,_,_,run,halt,buf,_,_⟩ := from_result physicalBootGoal out
  have path : Arrived x.entry x.h T := by
    unfold Paid.entry
    rw [sk,h,em]
    exact run
  have bytes := head.buffer front launch held x.rootWords path halt (here.trans offer.arrived)
  let l : Receipt := ⟨x,d,g,u,z₀,a,b,v,i,right,y,r,here,offer,head,front,launch,held⟩
  refine ⟨l,sk,h,em,roots,pos,?_,?_,bytes.trans (congrArg some buf)⟩
  · change x.r = Signer.IssueWire.wire.salt z
    rw [Paid.r,Paid.entry,sk,h,em,idx,salt]
  · change x.a.toFin = (w.h (msg (Signer.IssueWire.wire.salt z) m)).toFin
    rw [Paid.a,Paid.entry,sk,h,em,idx,salt,queryAt w m hj] <;> rfl

#print axioms receiptOf
end ReturnChoice.Source

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
