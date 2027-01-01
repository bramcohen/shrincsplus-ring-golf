import ReaderMeasureGrid2752

/-! Entry 50 (census 9.1.1): common family equality across columns on a completed grid.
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

theorem Ready2752.GateFamilies.checked
    (ω : m.Grid n) (a s : Fin (2^128)) :
    (m.gates n ω a s).fams = (m.data ω.1).fs (m.opening ω.1) :=
  (m.book.atIndex (m.visit n ω (a, s)).1).gate_families (a, s) (ω.2.2 (a, s)).2

#print axioms Ready2752.GateFamilies.checked
end
end Uniform2752.Reader.Prep.Measure.Common
