import ReaderInstalledReceiptSplit2752
import ReaderInstalledFirstOrder2752
import ReaderInstalledOrders2752
import SignLogA5Packed2752

/-! See ReaderInstalledProducer2752 §52. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Issue (Prefix Endpoint ownerStop)
open Issue.Opening (Typed log_not_issued)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem ReturnedOffer.paidOrder {x : Paid} {v t : MachineState}
    (out : ReturnedOffer x v t) : PaidOrder x := by
  have offer := out.offer
  obtain ⟨path,⟨l,r,n,ps,fields⟩,_⟩ := PathWire.Selected.witness offer
  have typed : Typed t := ⟨l,r,n,ps,PathWire.profile x.p,offer.ok.head.attach path,fields⟩
  obtain ⟨endState,_,pack,_,endpoint,yes,_⟩ := packed x.h t typed
  obtain ⟨d,w,u,s,_,_,launch,cut,front,_,_,pre,post,_⟩ := out
  have full := ((front.pre.trans pre).trans post).trans pack
  have ready := cut.facts.2.1
  obtain ⟨z,a,b,f,logged⟩ := firstSeeksForward launch ready
  have rows := (RowRead.fromLog f launch logged.erase).rows
  obtain ⟨m,_,_,_,left,_,alt⟩ := f.linkedReceipts launch cut logged ready rows
  rcases alt with ⟨⟨_,_,_,_,_,_,_,order⟩,_⟩ | ⟨k,_,⟨retry,_⟩,_⟩
  · exact order
  · obtain ⟨stop,tail,_,pc,_⟩ := ownerCut x.h m k retry
    have last : Endpoint image ownerStop stop := .inl (.inl pc)
    have other := (f.pre.trans left.1).trans tail
    have same : endState = stop := by
      have ends {q : Hash} {a b c : MachineState} {i j : ℕ}
          (first : Prefix image q ownerStop a b i) (one : Endpoint image ownerStop b)
          (second : Prefix image q ownerStop a c j) (two : Endpoint image ownerStop c) : b = c :=
        congrArg Prod.fst ((first.finish one (show i ≤ i+j by omega)).symm.trans
          (second.finish two (show j ≤ i+j by omega)))
      exact ends full endpoint other last
    rw [same,log_not_issued stop pc] at yes
    contradiction

#print axioms ReturnedOffer.paidOrder
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (Trial)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Paid ReturnedOffer firstHash firstHash_top firstHash_order firstHash_passed)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.Phys (selectPhys_some)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

theorem orderAtOffer {w : Trial Empty} {m : Message} {pair : Node × Node}
    {p : Uniform2752.Digest.Place} {x : Paid} {v t : MachineState}
    (top : evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some pair)
    (key : x.sk = w.sk) (msg : x.m = m) (place : x.p = p)
    (hash : x.h = w.h ∨ x.h = firstHash w.sk m w.h x.a)
    (out : ReturnedOffer x v t) : OrderAt w m pair p := by
  have scan := x.top
  have hit := (selectPhys_some x.selected).1
  obtain ⟨pass,order⟩ := out.paidOrder
  rw [key] at scan
  rw [key,msg,place] at pass order
  rw [place] at hit
  rcases hash with eq | eq
  · rw [eq] at scan pass order
    rw [Option.some.inj (scan.symm.trans top)] at hit
    exact ⟨pass,x.r,x.a,hit,order⟩
  · rw [eq] at scan pass order
    rw [Option.some.inj (scan.symm.trans (firstHash_top m x.a top))] at hit
    exact ⟨firstHash_passed.mp pass,x.r,x.a,hit,firstHash_order.mp order⟩

#print axioms orderAtOffer
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
