import Uniform2752NonceFields

/-! Assemble LocalFacts at a common public prefix. See NonceRun2752.md. -/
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
open Channel _root_.Alias29.TableRun Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary Windows RateAudit Counter92 Channel.Live
open Uniform2754.Calls.Wire (Ring)
variable {p : P} {loc : Query → P} {u : ℕ}
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
variable {Ω C : Type} {N : ℕ} {D : Finset Query}
    {B : Draw Ω K V N D} {ω : {o // B.usable o}} {i j : Half}
    {v : Trial K} {a : VisitWitness v D C p}

structure ReplayFields (loc : Query → P) (a : VisitWitness v D C p)
    (g : QuarterGate a V) (G : ReaderGateP CappedWriter.size K V) where
  point : a.old.P = v.P
  active : Hash → P → Prop
  earlier : ∀ r, r ≠ p → a.old.kept r → active (snapshot p D a.old.h) r
  later : ∀ r, r ≠ p → active (snapshot p D v.h) r → v.kept r
  view : Hash → GateView K V
  source : SameFields loc p (view (snapshot p D a.old.h)) (viewOf g.G)
  target : SameFields loc p (viewOf G) (view (snapshot p D v.h))

def localFacts (draw : OnDraw v B ω i j) (place : M → P)
    (h : ∀ q, VisitWitness v D C (place q)) (g : ∀ q, QuarterGate (h q) V)
    (inj : Function.Injective place)
    (write : ∀ u, u < v.N → v.Agree u → v.Active u →
      IsSign v.p v.tree v.x u → v.Agree (u+1))
    (room : ∀ q, (h q).stop < v.N)
    (fields : ∀ q, ReplayFields loc (h q) (g q) (B.gate ω i j)) :
    LocalFacts v place h (B.gate ω i j).M (B.gate ω i j).hid loc where
  point := fun q => (fields q).point
  retain := by
    intro q r ne
    refine ⟨readTest (place q) D (fun _ H => (fields q).active H r),?_,?_⟩
    · rw [readTestSeen]
      exact (fields q).earlier r ne
    · rw [readTestSeen]
      exact (fields q).later r ne
  write := fun q u lt => write u (lt_trans lt (room q))
  obs := fun q => readTest (place q) D (fun t H =>
    ((fields q).view H).seen loc (place q) (h q).old t)
  source := by
    intro q t _ _ _ seen
    rw [readTestSeen] at seen
    obtain ⟨addr,es,ask,missed,test⟩ := seen
    exact (g q).eventOfSeen (loc := loc)
      ⟨addr,es,ask,missed,(fields q).source.hit test⟩
  target := by
    intro q t lt ag _ event diff
    rw [readTestSeen]
    obtain ⟨addr,es,ask,missed,test⟩ := seenOnDraw draw event diff
    exact ⟨addr,es,sourceAsk lt (transferred place h g inj q t lt.le) ag ask,
      missed,(fields q).target.hit test⟩

#print axioms localFacts
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
