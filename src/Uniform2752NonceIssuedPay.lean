import Uniform2752NonceBankPay
import SignLogS11Miss2752

/-! Each successful installed reply pays the place read at its salt. See NonceRun2752.md. -/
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
open _root_.Alias29.U2752
open _root_.Alias29.U2752.LogCap.BootProof (physicalBootGoal outerMiss topAgreement)
open _root_.Alias29.U2752.Top (root scanFull)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer (from_result)
open _root_.Alias29.U2752.SignerLog.History (im)
open Uniform2752.Reader.Program (queryList)

theorem issuedPay (height : w.P.h = 197) (token : w.P.T = 75723)
    {m : Message} {z : Signature CappedWriter.size}
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z) :
    w.place m z ∈ signPayments w.sk m w.h := by
  obtain ⟨T,_,_,_,run,halt,buf,_,_⟩ := from_result physicalBootGoal out
  unfold signPayments
  cases top : evalWithAnswerFn w.h (root scanFull w.sk) with
  | none =>
    obtain ⟨t,arr,pc,bad⟩ := outerMiss w.sk m w.h top
    have miss : Issued.Path w.h im True (fun _ => False) t := SignerLog.CapIssue.miss pc bad
    exact ((arr.peel run halt).halt_post halt miss fun _ e => e.elim).elim
  | some pair =>
    obtain ⟨tree,boot⟩ := (topAgreement w.sk m w.h pair top).returned
    obtain ⟨arr,scan,_,_⟩ := boot.arrivedBank top
    exact bankPay w height token top boot run halt buf (2^25) (i := 0) rfl arr scan

theorem paySupport (height : w.P.h = 197) (token : w.P.T = 75723)
    {p : P} {zeros : Zeros p} {j : ℕ}
    (reads : ∀ i < j, ∀ m, signingAt w i m →
      ∀ q ∈ queryList w.h (programs .sign (w.sk,m)), CutCell p zeros q →
        p ∈ signPayments w.sk m w.h) :
    PaySupport w p zeros j where
  issued := fun _ _ _ out eq => eq ▸ issuedPay w height token out
  read := reads

#print axioms issuedPay
#print axioms paySupport
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
