import ReaderMeasureMean2752

/-! Entry 66 (census 9.1): common gate columns on uniform reference rows.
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

private theorem row_families {d : Draw} {V : Type} (m : Common d V) (n : ℕ)
    (ω : m.Rows n) (a s : Fin (2^128)) :
    (m.atCell n ω a s).fams = (m.data ω.1.1).fs (m.opening ω.1.1) :=
  ((m.book.atIndex (m.book.space.cell n ω (a, s)).1).gate_families _ _).trans
    (congrArg (fun e : m.book.space.Exterior n => (m.data e.1).fs (m.opening e.1))
      (m.book.space.location n ω (a, s)).1)

private theorem row_bg {d : Draw} {V : Type} (m : Common d V) (n : ℕ)
    (ω : m.Rows n) (a s : Fin (2^128)) :
    (m.atCell n ω a s).bg = (m.data ω.1.1).bg (m.plan ω.1.1) (m.options ω.1.1) :=
  congrArg (fun e : m.book.space.Exterior n =>
    (m.data e.1).bg (m.plan e.1) (m.options e.1)) (m.book.space.location n ω (a, s)).1

theorem Ready2752.RowColumns.checked
    {d : Draw} {V : Type} (m : Common d V) (n : ℕ)
    (ω : m.Rows n) (a s b t : Fin (2^128)) :
    (m.atCell n ω a s).Δ = (m.atCell n ω b t).Δ ∧
    (m.atCell n ω a s).fams = (m.atCell n ω b t).fams ∧
    (m.atCell n ω a s).bg = (m.atCell n ω b t).bg :=
  ⟨(m.cell_layer n ω a s).trans (m.cell_layer n ω b t).symm,
   (row_families m n ω a s).trans (row_families m n ω b t).symm,
   (row_bg m n ω a s).trans (row_bg m n ω b t).symm⟩

#print axioms Ready2752.RowColumns.checked
end
end Uniform2752.Reader.Prep.Measure.Common
