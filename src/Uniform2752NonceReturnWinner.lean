import Uniform2752NonceReturnBlocked

/-! Retain the physical winner and its prefix of blocked picks. See NonceCount2752.md. -/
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


open Uniform2752.PhysSelect (addrEq excluded)
open Uniform2752.Digest (pick)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (FailedAt)
open _root_.Alias29.U2752.SignerLog.Scan (failedStage)
namespace BankHistory

def Winner (m : Message) (b : Node × Node) (z : Signature CappedWriter.size) :=
  ∃ i < 2^25, Signer.IssueWire.wire.salt z = saltAt (tailEntry w.sk m) w.h i ∧
    picked w m b i = some (w.place m z) ∧ Earlier w m b i ∧
    ∃ (x : Paid) v t, x.sk = w.sk ∧ x.h = w.h ∧ x.m = m ∧ x.roots = b ∧
      x.i = i ∧ x.p = w.place m z ∧ Arrived x.entry x.h x.t ∧ ReturnedOffer x v t

theorem bankWinner (height : w.P.h = 197) (token : w.P.T = 75723)
    (top : evalWithAnswerFn w.h (root scanFull w.sk) = some pair)
    (boot : LogCap.BootProof.Returned w.sk m w.h pair tree)
    (run : Arrived (tailEntry w.sk m) w.h T) (halt : Issued.Halt im T)
    {z : Signature CappedWriter.size}
    (buf : ShrincsGolf.readOutput SignerLog.sub.sizes SignerLog.sub.layout .sign T = z)
    (fuel : ℕ) {i j : ℕ} {fs : Uniform2752.Loop.History P} {s : MachineState}
    (bound : i + fuel = 2^25) (arr : Arrived (tailEntry w.sk m) w.h s)
    (scan : ScanB (tailEntry w.sk m) tree w.h (mark pair) fs i j s) (prior : Past w m pair i fs) :
    Winner w m pair z := by
  induction fuel generalizing i j fs s with
  | zero =>
    have live := scan.1.live.2
    omega
  | succ n ih =>
    have hi : i < 2^25 := by omega
    obtain ⟨_,_,u,step,_,route⟩ := dispatch_banked scan
    have here := arr.scan scan.1 step
    rcases route with ⟨miss,cut⟩ | ⟨p,sel,pay⟩
    · exact ih (by omega) here (live_cut here run halt cut) (prior.skip miss)
    change selectPhys (mark pair) fs (answer (tailEntry w.sk m) w.h i) = some p at sel
    obtain ⟨_,_,start,front⟩ := boot.arrivedBank top
    let x : Paid := ⟨w.sk,m,w.h,pair,tree,fs,i,j,s,u,p,top,boot,front,start,scan.1,sel,pay⟩
    rcases paidSplit x scan.2 with ⟨row,t,failed,bad⟩ | ⟨v,t,out⟩
    · have save := failed
      obtain ⟨path,back,zero,bank,_⟩ := failed
      obtain ⟨e,again,cut⟩ := back.zero_banked LogCap.installed bank zero
      have atE := (here.trans path).trans again
      have next := live_cut atE run halt cut
      exact ih (i := i+1) (by omega) atE next (prior.fail sel (failedStage row)
        (fun v eq => ⟨x,row,t,rfl,rfl,rfl,rfl,here,save,bad,eq⟩))
    · obtain ⟨_,_,_,_,salt⟩ := from_offer run halt (here.trans out.arrived) out.offer
      rw [buf] at salt
      have pos := selectedPlace w height token hi sel salt
      refine ⟨i,hi,salt,?_,prior.past,x,v,t,rfl,rfl,rfl,rfl,rfl,pos.symm,here,out⟩
      rw [pos]
      exact (selectPhys_some sel).1


theorem issuedWinner (height : w.P.h = 197) (token : w.P.T = 75723)
    {m : Message} {z : Signature CappedWriter.size}
    (top : evalWithAnswerFn w.h (root scanFull w.sk) = some pair)
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z) :
    Winner w m pair z := by
  obtain ⟨T,_,_,_,run,halt,buf,_,_⟩ := from_result physicalBootGoal out
  obtain ⟨tree,boot⟩ := (topAgreement w.sk m w.h pair top).returned
  obtain ⟨arr,scan,_,_⟩ := boot.arrivedBank top
  exact bankWinner w height token top boot run halt buf (2^25) (i := 0) rfl arr scan start

#print axioms bankWinner
#print axioms issuedWinner
end BankHistory
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
