import ReaderMeasureGrid2752

/-! Entry 52 (census 9.2.3): prescribed words agree across columns on a completed grid.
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

theorem Ready2752.PrescribedWords.checked
    (ω : m.Grid n) (a s b t : Fin (2^128)) :
    let F := (m.data ω.1).fs (m.opening ω.1)
    ∀ q c, gateAt F q = some c → (F c.1).Presc c.2 →
      (m.gates n ω a s).T q = (m.gates n ω b t).T q := by
  intro F
  have hL : TableWord (m.gates n ω a s).fams (m.gates n ω a s).T := (m.gates n ω a s).place.2.1
  have hR : TableWord (m.gates n ω b t).fams (m.gates n ω b t).T := (m.gates n ω b t).place.2.1
  rw [same_families m n ω a s] at hL
  rw [same_families m n ω b t] at hR
  intro q c hq hp
  exact (hL q c hq hp).trans (hR q c hq hp).symm

#print axioms Ready2752.PrescribedWords.checked
end
end Uniform2752.Reader.Prep.Measure.Common
