import Uniform2752NonceScope

/-!
# Entry 36 (`1.1.1.13.4.8.1`): `WriterScope`

Transports trial agreement and `Diff` at a simulated state across two oracles
agreeing on `D ⊇ rawScope w.sk w.tree` (`TrialScope2752.md`).
-/

set_option autoImplicit false

open ShrincsGolf OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2752.Reader.PM
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.CappedWriter (Trial programs)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Channel
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Channel.Live
open scoped Classical

section
variable {K : Type} (w : Trial K) {D : Finset Query} {H : Hash}

theorem Ready2752.WriterScope.checked
    (agree : ∀ q ∈ D, H q = w.h q)
    (sub : rawScope w.sk w.tree ⊆ D) (i : ℕ)
    (same : real programs w.sk H w.p w.tree i = Run w.p w.tree w.x i) :
    w.Agree i ∧
    (Diff programs w.sk H w.p w.tree w.x (Run w.p w.tree w.x i) ↔
     Diff programs w.sk w.h w.p w.tree w.x (Run w.p w.tree w.x i)) := by
  obtain ⟨e, c⟩ := scopeWalk w agree sub i
  have ag : w.Agree i := e.symm.trans same
  refine ⟨ag, ?_⟩
  rw [show real programs w.sk w.h w.p w.tree i = Run w.p w.tree w.x i from ag] at c
  have step := (scopeStep w agree (Run w.p w.tree w.x i) c).1
  simp only [Diff, step]

end

#print axioms Ready2752.WriterScope.checked
