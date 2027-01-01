import Uniform2752NonceOffered
import SignLogRetainedWords2752

/-! Recover a local packing row from paid terminal data. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {K V M : Type} (w : Trial K)

def issuedKey (w : Trial K) (m : Message) (z : Signature CappedWriter.size) :
    ReaderService.TicketRow.Key :=
  let r := _root_.Alias29.U2752.Signer.IssueWire.wire.salt z
  (r, (w.h (_root_.Alias29.U2752.Issued.SplitSalt.ask m r)).toFin)
open RiscvZkvm.Rv64
open _root_.Alias29.U2752
open _root_.Alias29.U2752.LogCap (tailEntry answer saltAt)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived dispatch_banked)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer (from_offer from_result live_cut)
open _root_.Alias29.U2752.SignerLog.History (im)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid ScanB paidSplit)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.U2752.Top (root scanFull)
open _root_.Alias29.Images.FieldTree (Node)
open Uniform2752.GiveUp.Phys (selectPhys selectPhys_some)
open _root_.Alias29.Contest
attribute [local irreducible] _root_.Alias29.Contest.SaltWire.index
variable {m : Message} {tree T : MachineState} {pair : Node × Node}


open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (ReturnedOffer)
open _root_.Alias29.U2752.LogCap.BootProof (physicalBootGoal outerMiss topAgreement)


open ReaderService (TicketRow)
open _root_.Alias29.U2752.Verifier.Descriptors (profileIndex)

theorem paidPack {x : Paid} {v t : MachineState}
    (out : ReturnedOffer x v t) (here : Arrived x.entry x.h x.t)
    (run : Arrived x.entry x.h T) (halt : Issued.Halt im T)
    {z : Signature CappedWriter.size}
    (buf : ShrincsGolf.readOutput SignerLog.sub.sizes SignerLog.sub.layout .sign T = z)
    (q : TicketRow.Key) (first : q.1 = Signer.IssueWire.wire.salt z) :
    ∃ row : TicketRow, row.pack q = some z := by
  have atI := here.trans out.arrived
  obtain ⟨_,_,_,_,salt⟩ := from_offer run halt atI out.offer
  rw [buf] at salt
  obtain ⟨d,w₀,u,beg,a,b,right,y,r,head,front,launch,held⟩ := out.keptHead
  have packed := head.buffer front launch held x.rootWords run halt atI
  let l := r.reads
  let row : TicketRow := ⟨profileIndex r.a,fun i _ => l.saved i,l.left,l.right,l.bank,
    l.nonce,l.ring,l.root,l.leaf,r.o⟩
  have src : row.Sources q (profileIndex r.a) r.reads r.o := by
    refine ⟨rfl,?_,rfl,rfl,fun _ => rfl,fun _ => rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩
    change q.1.val = (SignerLog.CapIssue.salt x.entry x.h x.n).val
    rw [x.salt_eq,first,salt]
  refine ⟨row,src.result (fun _ _ => rfl) ?_⟩
  exact packed.trans (congrArg some buf)

theorem bankPack
    (top : evalWithAnswerFn w.h (root scanFull w.sk) = some pair)
    (boot : LogCap.BootProof.Returned w.sk m w.h pair tree)
    (run : Arrived (tailEntry w.sk m) w.h T) (halt : Issued.Halt im T)
    {z : Signature CappedWriter.size}
    (buf : ShrincsGolf.readOutput SignerLog.sub.sizes SignerLog.sub.layout .sign T = z)
    (fuel : ℕ) {i j : ℕ} {fs : Uniform2752.Loop.History P} {s : MachineState}
    (bound : i + fuel = 2^25) (arr : Arrived (tailEntry w.sk m) w.h s)
    (scan : ScanB (tailEntry w.sk m) tree w.h (mark pair) fs i j s) :
    ∃ row : TicketRow, row.pack (issuedKey w m z) = some z := by
  induction fuel generalizing i j fs s with
  | zero =>
    have live := scan.1.live.2
    omega
  | succ n ih =>
    have hi : i < 2^25 := by omega
    obtain ⟨_,_,u,step,_,route⟩ := dispatch_banked scan
    have here := arr.scan scan.1 step
    rcases route with ⟨_,cut⟩ | ⟨p,sel,pay⟩
    · exact ih (by omega) here (live_cut here run halt cut)
    change selectPhys (mark pair) fs (answer (tailEntry w.sk m) w.h i) = some p at sel
    obtain ⟨_,_,start,front⟩ := boot.arrivedBank top
    let x : Paid := ⟨w.sk,m,w.h,pair,tree,fs,i,j,s,u,p,top,boot,front,start,scan.1,sel,pay⟩
    rcases paidSplit x scan.2 with ⟨row,t,failed,bad⟩ | ⟨v,t,out⟩
    · obtain ⟨path,back,zero,bank,_⟩ := failed
      obtain ⟨e,again,cut⟩ := back.zero_banked LogCap.installed bank zero
      have atE := (here.trans path).trans again
      have next := live_cut atE run halt cut
      exact ih (i := i+1) (by omega) atE next
    · exact paidPack out here run halt buf (issuedKey w m z) rfl

theorem issuedPack {m : Message} {z : Signature CappedWriter.size}
    (top : evalWithAnswerFn w.h (root scanFull w.sk) = some pair)
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z) :
    ∃ row : TicketRow, row.pack (issuedKey w m z) = some z := by
  obtain ⟨T,_,_,_,run,halt,buf,_,_⟩ := from_result physicalBootGoal out
  obtain ⟨tree,boot⟩ := (topAgreement w.sk m w.h pair top).returned
  obtain ⟨arr,scan,_,_⟩ := boot.arrivedBank top
  exact bankPack w top boot run halt buf (2^25) (i := 0) rfl arr scan

#print axioms paidPack
#print axioms bankPack
#print axioms issuedPack
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
