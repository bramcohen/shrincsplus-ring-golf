import Uniform2752NonceIssuedPay

/-! See NonceCount2752.md. -/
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

def Offered (sk : SecretKey) (h : Hash) (p : P) :=
  ∃ (x : Paid) (v t : MachineState), x.sk = sk ∧ x.h = h ∧ x.p = p ∧
    Arrived (tailEntry x.sk x.m) x.h x.t ∧ ReturnedOffer x v t

theorem bankOffer (height : w.P.h = 197) (token : w.P.T = 75723)
    (top : evalWithAnswerFn w.h (root scanFull w.sk) = some pair)
    (boot : LogCap.BootProof.Returned w.sk m w.h pair tree)
    (run : Arrived (tailEntry w.sk m) w.h T) (halt : Issued.Halt im T)
    {z : Signature CappedWriter.size}
    (buf : ShrincsGolf.readOutput SignerLog.sub.sizes SignerLog.sub.layout .sign T = z)
    (fuel : ℕ) {i j : ℕ} {fs : Uniform2752.Loop.History P} {s : MachineState}
    (bound : i + fuel = 2^25) (arr : Arrived (tailEntry w.sk m) w.h s)
    (scan : ScanB (tailEntry w.sk m) tree w.h (mark pair) fs i j s) :
    Offered w.sk w.h (w.place m z) := by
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
    · obtain ⟨_,_,_,_,salt⟩ := from_offer run halt (here.trans out.arrived) out.offer
      rw [buf] at salt
      exact ⟨x,v,t,rfl,rfl,(selectedPlace w height token hi sel salt).symm,here,out⟩

theorem issuedOffer (height : w.P.h = 197) (token : w.P.T = 75723)
    {m : Message} {z : Signature CappedWriter.size}
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z) :
    Offered w.sk w.h (w.place m z) := by
  obtain ⟨T,_,_,_,run,halt,buf,_,_⟩ := from_result physicalBootGoal out
  cases top : evalWithAnswerFn w.h (root scanFull w.sk) with
  | none =>
    obtain ⟨t,arr,pc,bad⟩ := outerMiss w.sk m w.h top
    have miss : Issued.Path w.h im True (fun _ => False) t := SignerLog.CapIssue.miss pc bad
    exact ((arr.peel run halt).halt_post halt miss fun _ e => e.elim).elim
  | some pair =>
    obtain ⟨tree,boot⟩ := (topAgreement w.sk m w.h pair top).returned
    obtain ⟨arr,scan,_,_⟩ := boot.arrivedBank top
    exact bankOffer w height token top boot run halt buf (2^25) (i := 0) rfl arr scan

theorem atPlaceOffer (height : w.P.h = 197) (token : w.P.T = 75723)
    {p : P} {j : ℕ} (atP : w.AtPlace j p) : Offered w.sk w.h p := by
  obtain ⟨m,k,es,rel,z,_,out,loc⟩ := atP
  exact loc ▸ issuedOffer w height token out

#print axioms bankOffer
#print axioms issuedOffer
#print axioms atPlaceOffer
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
