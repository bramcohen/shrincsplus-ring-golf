import Uniform2752NonceLaunch

/-! Transfer the real sign and actual issue ordinal to the destination. See NonceRun2752.md. -/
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
variable {D : Finset Query} {B : Type} {v : Trial K} (place : M → P)
    (h : ∀ q, VisitWitness v D B (place q)) (g : ∀ q, QuarterGate (h q) V)
    (inj : Function.Injective place)

include g inj in
theorem transferred (q : M) (i : ℕ) (lt : i ≤ (h q).stop) :
    sessionAt (h q).old i = sessionAt v i := by
  let d := publicPaths place h g
  have a := (publicLaunch place h g inj).real
  exact throughLaunch false true (d.stop q) (d.path q)
    (d.deleted q) (d.externalAsk q) (d.released q) (d.input q)
    (a.trace q) (a.gateCoverage q) (a.grantLocality q) (a.clear q)
    (a.init q) (a.step q) i lt

include g inj in
theorem reachedSign (q : M) : realSign v (h q).stop := by
  have eq := transferred place h g inj q _ le_rfl
  obtain ⟨k,es,e⟩ := (h q).sign
  exact signingAtReal v (m := (h q).msg) ⟨k,es,eq.symm.trans e⟩

include inj in
theorem reachedNumber (q : M) :
    ((publicPaths place h g).ord q).1.val = realOrdinal v (h q).stop :=
  congrArg (fun s => CappedWriter.issues s.2) (transferred place h g inj q _ le_rfl)

#print axioms transferred
#print axioms reachedSign
#print axioms reachedNumber
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
