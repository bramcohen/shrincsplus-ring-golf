import Uniform2752NonceTrial

/-!
# Entry 38 (`1.1.1.13.4`): `ReachedWriter`

Derives `¬ Diff` at step `u` from `w.Agree u` and `w.Agree (u+1)`
(`TrajectoryReview2752.md`).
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
variable {K : Type} (w : Trial K) {u : ℕ}

theorem Ready2752.ReachedWriter.checked
    (ag : w.Agree u) (next : w.Agree (u+1)) :
    ¬ Diff programs w.sk w.h w.p w.tree w.x (Run w.p w.tree w.x u) := by
  unfold CappedWriter.Trial.Agree at ag next
  rw [real_succ, run_succ, ag] at next
  exact fun diff => diff next

end

#print axioms Ready2752.ReachedWriter.checked
