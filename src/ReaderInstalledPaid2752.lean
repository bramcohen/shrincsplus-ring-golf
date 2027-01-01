import ReaderInstalledOrders2752

/-! Extract the actual paid callback without any field hypothesis.
ReaderInstalledProducer2752 §14. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (Trial size programs PanelData)
open Channel Channel.Live
open ReaderService (TicketRow Panel)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog (sub)
open _root_.Alias29.U2752.LogCap (tailEntry)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer
open _root_.Alias29.U2752.SignerLog.History (im)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid ReturnedOffer paidSplit Visit)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (S)
open _root_.Alias29.U2752.SignerLog.Reader.Replay (Passed Witness PickedOrders picked_at WinningOrder)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Contest
open Uniform2752.Digest (Place pick)
open Uniform2752.Digest.Payment (held read_pick)
open Uniform2752.GiveUp.Phys (selectPhys_some)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
noncomputable section

variable {w : Trial Empty} {b : PanelData w} {m : Message}
    {pair : Node × Node} {tree T : MachineState}
    (d : w.InstalledAt b m pair tree)

def callbackAt (i : ℕ) (p : Uniform2752.Digest.Place) : Prop :=
  ∃ (x : Paid) (s t : MachineState),
    x.sk = w.sk ∧ x.m = m ∧ x.h = w.h ∧ x.i = i ∧ x.p = p ∧
    x.a = d.plan.word i ∧ x.r = b.d.line (b.r m) i ∧
    ReturnedOffer x s t ∧ Arrived (tailEntry w.sk m) w.h t

theorem paidCallback (run : Arrived (tailEntry w.sk m) w.h T) (halt : Issued.Halt im T) :
    Selected d.plan (callbackAt d) := by
  obtain ⟨arr,scan,start,front⟩ := d.boot.arrivedBank d.top
  refine from_banked run halt (fun _ => rfl) ?_ arr ⟨[],scan⟩
  intro i j fs old past atScan p sel u pay n c steps _ _
  let x : Paid := ⟨w.sk,m,w.h,pair,tree,fs,i,j,old,u,p,d.top,d.boot,front,start,atScan.1,sel,pay⟩
  rcases paidSplit x atScan.2 with ⟨r,t,failed,bad⟩|⟨s,t,out⟩
  · obtain ⟨toT,back,zero,bank,_⟩ := failed
    exact .inl ⟨t,r,toT,back,zero,bank,p,(selectPhys_some sel).1,bad⟩
  · have hi : i < 2^25 := by have := atScan.1.live.2; omega
    exact .inr ⟨x,s,t,rfl,rfl,rfl,rfl,rfl,rfl,Trial.panelSalt b m i hi,out,
      (past.scan atScan.1 steps).trans out.arrived⟩

def HitAt (v : Trial Empty) (msg : Message) (z : Signature size) (U : MachineState) : Prop :=
  ∃ (x : Paid) (s t : MachineState),
    x.sk = v.sk ∧ x.m = msg ∧ x.h = v.h ∧ v.kept x.p ∧
    issuedKey v msg z = (x.r,x.a.toFin) ∧
    ReturnedOffer x s t ∧ Arrived x.entry x.h t ∧
    Arrived x.entry x.h U ∧ Issued.Halt im U

include d in
theorem paidHit {z : Signature size} (kept : w.kept (w.place m z))
    (run : Arrived (tailEntry w.sk m) w.h T) (halt : Issued.Halt im T)
    (buf : readOutput sub.sizes sub.layout .sign T = z) : HitAt w m z T := by
  obtain ⟨i,j,fs,p,act,_,sel,x,s,t,sk,msg,hash,_,place,word,line,offer,here⟩ :=
    paidCallback d run halt
  have hi : i < 2^25 := by have := act.2; omega
  have f := offer.offer
  rw [hash] at f
  obtain ⟨_,_,_,_,salt⟩ := from_offer run halt here f
  rw [buf] at salt
  have ans : w.h (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt z)) = d.plan.word i := by
    rw [salt,line,b.frame m i hi] <;> rfl
  have ticket : issuedKey w m z = (x.r,x.a.toFin) := by
    unfold issuedKey
    exact Prod.ext salt (congrArg (fun a : BitVec 256 => a.toFin) (ans.trans word.symm))
  unfold Trial.place at kept
  rw [ans,read_pick d.height d.token (selectPhys_some sel).1] at kept
  refine ⟨x,s,t,sk,msg,hash,place.symm ▸ kept,ticket,offer,?_,?_,halt⟩
  · unfold Paid.entry
    rw [sk,msg,hash]
    exact here
  · unfold Paid.entry
    rw [sk,msg,hash]
    exact run

#print axioms paidCallback
#print axioms paidHit
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
