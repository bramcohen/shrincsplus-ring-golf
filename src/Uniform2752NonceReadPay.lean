import Uniform2752NonceReadBank

/-! Physical read and output support from the same banked run. See NonceRun2752.md. -/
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

theorem readPay (clear : w.Clear) {m : Message} {p : P} {zeros : Zeros p} {q : Query}
    (read : q ∈ queryList w.h (programs .sign (w.sk,m))) (cut : CutCell p zeros q)
    (locality : VisitRead p q) : p ∈ signPayments w.sk m w.h := by
  obtain ⟨_,z,_,out,_⟩ := CappedWriter.honest_outputs SignerLog.sub w.D w.sk w.h
    w.cover clear.1.1 m
  obtain ⟨T,_,_,_,run,halt,_,_,_⟩ := from_result physicalBootGoal out
  unfold signPayments
  cases top : evalWithAnswerFn w.h (root scanFull w.sk) with
  | none =>
    obtain ⟨t,arr,pc,bad⟩ := outerMiss w.sk m w.h top
    have miss : Issued.Path w.h im True (fun _ => False) t := SignerLog.CapIssue.miss pc bad
    exact ((arr.peel run halt).halt_post halt miss fun _ e => e.elim).elim
  | some pair =>
    obtain ⟨tree,boot⟩ := (topAgreement w.sk m w.h pair top).returned
    obtain ⟨arr,scan,start,_⟩ := boot.arrivedBank top
    exact readBank w cut locality top boot run halt (2^25) (i := 0) rfl arr scan
      (throughStartup start cut (signRead out read))

theorem bankSupport (height : w.P.h = 197) (token : w.P.T = 75723)
    (clear : w.Clear) (p : P) (zeros : Zeros p) (j : ℕ)
    (locality : ∀ q, CutCell p zeros q → VisitRead p q) : PaySupport w p zeros j :=
  paySupport w height token fun _ _ _ _ q mem cut =>
    readPay w clear mem cut (locality q cut)

#print axioms readPay
#print axioms bankSupport
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
