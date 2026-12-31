import Uniform2752NonceReplayFields

/-! Read the old gate only up to the marked stop. See NoncePriorRelease2752. -/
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

def markedFacts (draw : OnDraw v B ω i j) (place : M → P)
    (h : ∀ q, VisitWitness v D C (place q)) (g : ∀ q, QuarterGate (h q) V)
    (inj : Function.Injective place)
    (point : ∀ q, (h q).old.P = v.P)
    (active : ∀ q r, r ≠ place q → (h q).old.kept r → v.kept r)
    (write : ∀ q t, t < (h q).stop → v.Agree t → v.Active t →
      IsSign v.p v.tree v.x t → v.Agree (t+1))
    (carry : ∀ q t, t < (h q).stop → ∀ addr es,
      Ask (h q).old.p (h q).old.tree (h q).old.x t addr es →
      (viewOf (B.gate ω i j)).hit loc (place q) addr es →
      (viewOf (g q).G).hit loc (place q) addr es) :
    LocalFacts v place h (B.gate ω i j).M (B.gate ω i j).hid loc where
  point := point
  retain := by
    intro q r ne
    refine ⟨readTest (place q) D (fun _ _ => (h q).old.kept r),?_,?_⟩
    · rw [readTestSeen]
      exact id
    · rw [readTestSeen]
      exact active q r ne
  write := write
  obs := fun q => readTest (place q) D (fun t _ =>
    (viewOf (g q).G).seen loc (place q) (h q).old t)
  source := by
    intro q t _ _ _ seen
    rw [readTestSeen] at seen
    exact (g q).eventOfSeen (loc := loc) seen
  target := by
    intro q t lt ag _ event diff
    rw [readTestSeen]
    obtain ⟨addr,es,ask,missed,test⟩ := seenOnDraw draw event diff
    have old := sourceAsk lt (transferred place h g inj q t lt.le) ag ask
    exact ⟨addr,es,old,missed,carry q t lt addr es old test⟩

#print axioms markedFacts
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
