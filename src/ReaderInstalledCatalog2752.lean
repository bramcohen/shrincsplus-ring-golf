import ReaderInstalledReceiptSplit2752
import ReaderInstalledPieces2752

/-! See ReaderInstalledProducer2752 §42. -/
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
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (paidSplitForward Retained KeptHead AlignedUpper)
open Routed (LoggedAt)

variable {w : Trial Empty} {b : PanelData w} {m : Message}
    {pair : Node × Node} {tree T : MachineState}
    (d : w.InstalledAt b m pair tree)

def loggedCallbackAt (i : ℕ) (p : Uniform2752.Digest.Place) : Prop :=
  ∃ (x : Paid) (s t : MachineState),
    x.sk = w.sk ∧ x.m = m ∧ x.h = w.h ∧ x.i = i ∧ x.p = p ∧
    x.a = d.plan.word i ∧ x.r = b.d.line (b.r m) i ∧
    ReturnedOffer x s t ∧ LoggedAt x s ∧ Arrived (tailEntry w.sk m) w.h t

theorem loggedPaidCallback (run : Arrived (tailEntry w.sk m) w.h T) (halt : Issued.Halt im T) :
    Selected d.plan (loggedCallbackAt d) := by
  obtain ⟨arr,scan,start,front⟩ := d.boot.arrivedBank d.top
  refine from_banked run halt (fun _ => rfl) ?_ arr ⟨[],scan⟩
  intro i j fs old past atScan p sel u pay n c steps _ _
  let x : Paid := ⟨w.sk,m,w.h,pair,tree,fs,i,j,old,u,p,d.top,d.boot,front,start,atScan.1,sel,pay⟩
  rcases paidSplitForward x atScan.2 with ⟨r,t,failed,bad⟩|⟨s,t,out,log⟩
  · obtain ⟨toT,back,zero,bank,_⟩ := failed
    exact .inl ⟨t,r,toT,back,zero,bank,p,(selectPhys_some sel).1,bad⟩
  · have hi : i < 2^25 := by have := atScan.1.live.2; omega
    exact .inr ⟨x,s,t,rfl,rfl,rfl,rfl,rfl,rfl,Trial.panelSalt b m i hi,out,log,
      (past.scan atScan.1 steps).trans out.arrived⟩

def LoggedHitAt (v : Trial Empty) (msg : Message) (z : Signature size) (U : MachineState) : Prop :=
  ∃ (x : Paid) (s t : MachineState),
    x.sk = v.sk ∧ x.m = msg ∧ x.h = v.h ∧ v.kept x.p ∧
    issuedKey v msg z = (x.r,x.a.toFin) ∧
    ReturnedOffer x s t ∧ LoggedAt x s ∧ Arrived x.entry x.h t ∧
    Arrived x.entry x.h U ∧ Issued.Halt im U

include d in
theorem loggedPaidHit {z : Signature size} (kept : w.kept (w.place m z))
    (run : Arrived (tailEntry w.sk m) w.h T) (halt : Issued.Halt im T)
    (buf : readOutput sub.sizes sub.layout .sign T = z) : LoggedHitAt w m z T := by
  obtain ⟨i,j,fs,p,act,_,sel,x,s,t,sk,msg,hash,_,place,word,line,offer,log,here⟩ :=
    loggedPaidCallback d run halt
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
  refine ⟨x,s,t,sk,msg,hash,place.symm ▸ kept,ticket,offer,log,?_,?_,halt⟩
  · unfold Paid.entry
    rw [sk,msg,hash]
    exact here
  · unfold Paid.entry
    rw [sk,msg,hash]
    exact run

#print axioms loggedPaidCallback
#print axioms loggedPaidHit
namespace Routed
abbrev Catalog := Uniform2752.Digest.Place → TicketRow.Key → Option Pieces

def supply (get : Catalog) : Supply := fun p q => (get p q).bind Pieces.parts

def Placed (w : Trial Empty) (m : Message) (get : Catalog) : Prop :=
  ∀ (x : Paid), x.sk = w.sk → x.m = m → x.h = w.h → w.kept x.p →
    ∀ d v z s i (r : Retained x d v z s i),
      ReturnedOffer x s i → LoggedAt x s → Arrived x.entry x.h i → KeptHead r →
      ∃ q, get x.p (ticket x) = some q ∧ Matches r q ∧
        ∀ l, AlignedUpper q.upper l (r.pr.first (Attached.lower l))

theorem outputOfCatalog {U₀ : Loc → Lab} {get : Catalog} (d : w.InstalledAt b m pair tree)
    (scan : evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some pair)
    (g : Genuine w.h w.sk U₀) (placed : Placed w m get) :
    OutputRows w (table pair w.kept (assemble U₀ (supply get))) m := by
  intro sig _ kept T run halt buf
  obtain ⟨x,s,i,sk,msg,hash,live,keyEq,out,log,here,last,stop⟩ :=
    loggedPaidHit d kept run halt buf
  obtain ⟨e,v,u,z,a,c,t,y,r,head,f,l,k⟩ := out.keptHead
  obtain ⟨q,hit,agree,upper⟩ := placed x sk msg hash live e v z s i r out log here head
  obtain ⟨part,ok,same,aligned⟩ := agree.project
  have entry : supply get x.p (ticket x) = some part := by
    rw [supply,hit]
    exact ok
  have gen : Genuine x.h x.sk U₀ := by rw [hash,sk]; exact g
  obtain ⟨data,found,good,link⟩ :=
    assemble_hit entry out r head log gen aligned (by rw [same]; exact upper)
  have top := x.top
  rw [sk,hash] at top
  have roots : pair = x.roots := Option.some.inj (scan.symm.trans top)
  rw [keyEq,roots]
  exact ⟨data.row x.roots x.p,x,e,v,u,z,a,c,s,t,i,y,r,routed live found,head,f,l,k,
    x.rootWords,last,stop,here,sources r good,link⟩

#print axioms outputOfCatalog
end Routed
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
