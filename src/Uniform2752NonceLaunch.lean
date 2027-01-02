import Uniform2752NonceSession

/-! LaunchInputs on clear trial witnesses, even when the target is unusable. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open ShrincsGolf
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.ReaderService
open Uniform2752.Reader.PM
open Channel _root_.Alias29.TableRun Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary Windows RateAudit Counter92 Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
namespace Population.Nonce
open CappedWriter (Trial)
open Physical (Locator isQuarter siteZeros deletedAt releasedAt FirstAsk)
open Uniform2754.Calls.Wire (Ring)
variable {D : Finset Query} {K V M B : Type} {v : Trial K} {p : P}

structure QuarterGate (a : VisitWitness v D B p) (V : Type) where
  G : ReaderGateP CappedWriter.size K V
  tape : Tp a.old.N
  service : a.old.p = (schema G.Δ).service tape
  event : a.old.E = InputEvent G.Δ a.old.x a.old.tree tape
    (OtherEvent G.fams G.Δ a.old.x a.old.tree tape)
  shape : G.Q.isQ = isQuarter
  apart : FamDisj G.fams
  L : Locator
  layout : ∀ r : Ring, isQuarter r → G.Q.zeros r = L r.p r.site
  zeros : a.pair.zeros = siteZeros G L p
  hidden : ∀ i < a.stop, ¬ releasedAt G a.old.x a.old.tree tape p a.pair.zeros i

variable {a : VisitWitness v D B p}

theorem QuarterGate.first (g : QuarterGate a V) (i : ℕ)
    (read : deletedAt a.old.p a.old.tree a.old.x p a.pair.zeros i)
    (prior : ∀ j < i, ¬ deletedAt a.old.p a.old.tree a.old.x p a.pair.zeros j) :
    FirstAsk p (releasedAt g.G a.old.x a.old.tree g.tape p a.pair.zeros i) (a.old.E i) := by
  rw [g.service,g.zeros] at read prior
  rw [g.event,g.zeros]
  exact Physical.schemaFirst g.G a.old.x a.old.tree g.tape g.shape g.apart g.L g.layout read prior

variable (place : M → P) (h : ∀ q, VisitWitness v D B (place q))
    (g : ∀ q, QuarterGate (h q) V)

def publicPaths : RealData M (Session CappedWriter.size) where
  ord := fun q => (h q).serial
  stop := fun q => (h q).stop
  path := fun q side => if side then sessionAt v else sessionAt (h q).old
  deleted := fun q => deletedAt (h q).old.p (h q).old.tree (h q).old.x (place q) (h q).pair.zeros
  externalAsk := fun q i => ∃ addr es, Ask (h q).old.p (h q).old.tree (h q).old.x i addr es
  released := fun q => releasedAt (g q).G (h q).old.x (h q).old.tree (g q).tape
    (place q) (h q).pair.zeros
  input := fun q => (h q).old.E
  atCall := atStamp v place

theorem publicLaunch (inj : Function.Injective place) :
    LaunchInputs (publicPaths place h g) place where
  trace := by
    rintro q i _ ⟨j,es,ask⟩
    exact ⟨_,es,ask⟩
  first := fun q i _ read _ prior => (g q).first i read prior
  grantLocality := fun q => (g q).hidden
  clear := fun q i lt event => (h q).clear.2.2 ⟨i,lt_trans lt (h q).time,event⟩
  init := fun q => congrArg (fun t => (t,([] : History CappedWriter.size))) (h q).tree
  step := fun q _ lt eq miss => (h q).sameStep lt eq miss
  payment := fun q eq => atStamp_eq v inj ((h q).stamped eq)

#print axioms QuarterGate.first
#print axioms publicLaunch
end Population.Nonce
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
