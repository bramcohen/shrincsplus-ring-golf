import Uniform2752NonceDraw

/-!
# Entry 40 (`1.1.1.13.4.8.5`): `WriterGrid`

Excludes `Diff` on the grid draw at an agreed active sign step given `OnDraw`
and `advance` (`SelectedWriter2752.md`).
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
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open _root_.Alias29.Contest (extend)
open scoped Classical

section
variable {K : Type} (w : Trial K)

theorem Ready2752.WriterGrid.checked
    {Ω V : Type} {N : ℕ} {D : Finset Query}
    (B : Draw Ω K V N D) (ω : {o // B.usable o}) (a s : Half)
    (onGrid : OnDraw w B ω a s)
    (advance : ∀ t < w.N, w.Agree t → w.Active t →
      IsSign w.p w.tree w.x t → w.Agree (t+1))
    (i : ℕ) (hi : i < N)
    (same : real programs (key a s) (B.oracle ω a s)
        (gridServiceP B.layer B.suffix ω) (B.tree ω) i =
      Run (gridServiceP B.layer B.suffix ω) (B.tree ω) (B.labels ω) i)
    (sign : IsSign (gridServiceP B.layer B.suffix ω)
      (B.tree ω) (B.labels ω) i) (active : w.Active i) :
    ¬ Diff programs (key a s) (B.oracle ω a s)
      (gridServiceP B.layer B.suffix ω) (B.tree ω) (B.labels ω)
      (Run (gridServiceP B.layer B.suffix ω) (B.tree ω) (B.labels ω) i) := by
  have agree : ∀ q ∈ D, B.oracle ω a s q = w.h q := by
    intro q mem
    rw [onGrid.hash, Draw.lastTable, dif_pos ω.property]
    simp only [extend, dif_pos mem]
    rfl
  rw [← onGrid.seed, ← onGrid.service, ← onGrid.tree, ← onGrid.labels] at same sign ⊢
  rw [← onGrid.size] at hi
  obtain ⟨e, c⟩ := scopeWalk w agree onGrid.domain i
  have ag : w.Agree i := e.symm.trans same
  rw [show real programs w.sk w.h w.p w.tree i = Run w.p w.tree w.x i from ag] at c
  have step := (scopeStep w agree (Run w.p w.tree w.x i) c).1
  have hiff : Diff programs w.sk (B.oracle ω a s) w.p w.tree w.x (Run w.p w.tree w.x i) ↔
      Diff programs w.sk w.h w.p w.tree w.x (Run w.p w.tree w.x i) := by
    simp only [Diff, step]
  have next : w.Agree (i+1) := advance i hi ag active sign
  have noDiff : ¬ Diff programs w.sk w.h w.p w.tree w.x (Run w.p w.tree w.x i) := by
    unfold CappedWriter.Trial.Agree at ag next
    rw [real_succ, run_succ, ag] at next
    exact fun diff => diff next
  exact fun diff => noDiff (hiff.mp diff)

end

#print axioms Ready2752.WriterGrid.checked
