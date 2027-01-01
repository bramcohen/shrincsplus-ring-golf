import Uniform2752NonceTrial

/-!
# Entry 39 (`1.1.1.13.4.8.4`): `AgreeNext`

Equivalence between successor agreement `w.Agree (i+1)` and `¬ Diff` at step `i`
given `w.Agree i` (`SelectedWriter2752.md`).
-/

set_option autoImplicit false

open ShrincsGolf OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2752.Reader.PM
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.CappedWriter (Trial programs)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Channel
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Channel.Live
open scoped Classical

section
variable {K : Type} (w : Trial K)

theorem Ready2752.AgreeNext.checked
    (i : ℕ) (ag : w.Agree i) :
    w.Agree (i+1) ↔
      ¬ Diff programs w.sk w.h w.p w.tree w.x (Run w.p w.tree w.x i) := by
  unfold CappedWriter.Trial.Agree at ag ⊢
  rw [real_succ, run_succ, ag]
  exact ⟨fun h diff => diff h, fun h => not_not.mp h⟩

end

#print axioms Ready2752.AgreeNext.checked
