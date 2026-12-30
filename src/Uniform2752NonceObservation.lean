import Uniform2752NoncePrior

/-! One isolated observation shared by the source and destination. See NonceRun2752.md. -/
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
open Uniform2752.KeyTreeSep (QAll)
variable {D : Finset Query} {B : Type} {v : Trial K} {p : P}

structure Observation (p : P) where
  Result : Type
  program : OracleComp HashSpec Result
  away : QAll (Away p) program
  test : ℕ → Result → Prop

namespace Observation
variable (o : Observation p) (a : VisitWitness v D B p)

def records : RecordTests p := isolatedTests a.pair o.away o.test

def seen (h : Hash) (i : ℕ) := o.test i (evalWithAnswerFn h o.program)

theorem before (i : ℕ) : (o.records a).before i ↔ o.seen a.old.h i := by
  rw [a.source]
  change (∃ y, some (evalWithAnswerFn _ o.program) = some y ∧ o.test i y) ↔ _
  simp [seen]

theorem after (i : ℕ) : (o.records a).after i ↔ o.seen v.h i := by
  rw [a.target]
  change (∃ y, some (evalWithAnswerFn _ o.program) = some y ∧ o.test i y) ↔ _
  simp [seen]

theorem unchanged (i : ℕ) : o.seen a.old.h i ↔ o.seen v.h i := by
  rw [← o.before a,← o.after a,(o.records a).same]

#print axioms before
#print axioms after
#print axioms unchanged
end Observation
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
