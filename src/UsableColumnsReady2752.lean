import ReaderMeasureMean2752

/-! Entry 67 (census 9.1.1): Deep record and key on usable exterior columns.
See docs/reduction/RowGate2752.md. -/
namespace Uniform2752.Reader.Prep.Measure.Common
open ShrincsGolf Alias29.Shortage Finset
open Alias29.U2752.Coupled (dest fillFree)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.ReaderService (Desk)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (gridMean)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 550

theorem Ready2752.UsableColumns.checked
    {d : Draw} {V : Type} (m : Common d V) (n : ℕ)
    (Us : m.Rows n → Prop) (ω : {r // Us r}) (a s : Fin (2^128)) :
    (m.atCell n ω.val a s).Δ = m.delta n ω.val ∧
    (m.atCell n ω.val a s).sk = key a s :=
  ⟨m.cell_layer n ω.val a s, m.cell_key n ω.val a s⟩

#print axioms Ready2752.UsableColumns.checked
end
end Uniform2752.Reader.Prep.Measure.Common
