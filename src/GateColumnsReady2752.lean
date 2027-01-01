import ReaderMeasureGrid2752

/-! Entry 51 (census 9.1.2): common columns on a completed grid.
See docs/reduction/CommonGate2752.md. -/
namespace Uniform2752.Reader.Prep.Measure.Common
open ShrincsGolf Alias29.Shortage
open Alias29.U2752.SignerLog (sub)
open Alias29.U2752.Coupled (dest fillFree)
open Uniform2754.Compiler (Raw)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.ReaderService (Desk SitePlan Lookup)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (Data)
open Short2755.Primary.RootGame.Alias29.External.Projection (DigTab)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 550

variable {d : Draw} {V : Type} (m : Common d V) (n : ℕ)

private theorem same_families (ω : m.Grid n) (a s : Fin (2^128)) :
    (m.gates n ω a s).fams = (m.data ω.1).fs (m.opening ω.1) :=
  (m.book.atIndex (m.visit n ω (a, s)).1).gate_families (a, s) (ω.2.2 (a, s)).2

theorem Ready2752.GateColumns.checked
    (ω : m.Grid n) (a s b t : Fin (2^128)) :
    (m.gates n ω a s).Δ = (m.gates n ω b t).Δ ∧
    (m.gates n ω a s).fams = (m.gates n ω b t).fams ∧
    (m.gates n ω a s).bg = (m.gates n ω b t).bg :=
  ⟨(m.hΔ n ω a s).trans (m.hΔ n ω b t).symm,
   (same_families m n ω a s).trans (same_families m n ω b t).symm,
   rfl⟩

#print axioms Ready2752.GateColumns.checked
end
end Uniform2752.Reader.Prep.Measure.Common
