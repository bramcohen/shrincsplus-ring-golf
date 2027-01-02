import Uniform2752NonceReadSplit
import SignLogA5Packed2752

/-! See NonceRun2752.md. -/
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
open _root_.Alias29.U2752.SignerLog.History (im)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (issued)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening (Typed)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid ReturnedOffer readPaid)
open _root_.Alias29.U2752.Signer.Scan.PathWire.Selected (witness)
variable {q : Query} {p : P} {zeros : Zeros p}

theorem noOfferRead {x : Paid} {v t : MachineState} (offer : ReturnedOffer x v t)
    (read : recurs im x.h q t) : False := by
  obtain ⟨path,ty,_⟩ := witness offer.offer
  have typed : Typed t := by
    obtain ⟨l,r,n,ps,entry,count,ready,prof,eq⟩ := ty
    exact ⟨l,r,n,ps,_,offer.offer.ok.head.attach path,entry,count,ready,prof,eq⟩
  obtain ⟨z,i,pre,tr,_,yes,_⟩ :=
    SignerLog.Scan.TargetStages.Retry.A5.packed x.h t typed
  refine noHaltRead ?_ (throughTrace pre tr (by simp) read)
  unfold issued at yes
  split at yes
  next hf =>
    obtain ⟨mode,code⟩ := of_decide_eq_true yes
    exact ⟨hf,mode,code⟩
  next => cases yes

theorem installedVisitRead (del : CutCell p zeros q) : VisitRead p q := by
  intro x bank ne _ _ _ _ read
  rcases readPaid x bank del ne read with fail|⟨v,t,offer,rt⟩
  · exact fail
  · exact (noOfferRead offer rt).elim

theorem installedPay (height : w.P.h = 197) (token : w.P.T = 75723)
    (clear : w.Clear) (p : P) (zeros : Zeros p) (j : ℕ) :
    PaySupport w p zeros j :=
  bankSupport w height token clear p zeros j fun _ del => installedVisitRead del

#print axioms noOfferRead
#print axioms installedVisitRead
#print axioms installedPay
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
