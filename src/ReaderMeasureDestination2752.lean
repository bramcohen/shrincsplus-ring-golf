import ReaderMeasureMean2752

/-! The full grid destination has the pre-exchange table law.
See ReaderMeasureSpace2752, FF at the grid interface. -/
namespace Uniform2752.Reader.Prep.Measure.Common
open ShrincsGolf Alias29.Shortage
open Alias29.U2752.Coupled (destFull)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.ReaderService (Desk)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (gridMean)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 550

variable {d : Draw} {V : Type} (m : Common d V) (n : ℕ)

abbrev physical :=
  gridDestP (m.delta n) (fun r => r.1.2) (fun r => m.tree r.1.1) (fun _ => Desk.labels)
    (m.atCell n)

def exchanged (b : m.book.space.Leaf n) :=
  destFull (m.book.schedule n m.tree b.1) (m.book.table n b) b.2.2

theorem on_cell (ω : m.Rows n) (a s : Fin (2^128)) :
    m.physical n ω a s = m.exchanged n (m.book.space.cell n ω (a,s)) :=
  (m.cell_destination n ω a s).trans
    (m.book.after n (m.book.schedule n m.tree) (m.book.space.cell n ω (a,s))).symm

theorem physical_mean (G : m.book.space.Fine → (Query → Ans) → ℚ) :
    gridMean (fun ω a s => G (m.book.space.cell n ω (a,s)).1 (m.physical n ω a s)) =
      ∑ b : m.book.space.Leaf n, m.book.space.wt n b * G b.1 (m.book.table n b) := by
  simp_rw [m.on_cell n]
  exact (m.book.space.mean n (fun b => G b.1 (m.exchanged n b))).trans
    (m.book.invariant n (m.book.schedule n m.tree) G)

#print axioms on_cell
#print axioms physical_mean
end
end Uniform2752.Reader.Prep.Measure.Common
