import ReaderMeasureGrid2752

namespace Uniform2752.Reader.Prep.Measure.Common
open ShrincsGolf
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 550

variable {d : Draw} {V : Type} (m : Common d V) (n : ℕ)

theorem same_families (ω : m.Grid n) (a s : Fin (2^128)) :
    (m.gates n ω a s).fams = (m.data ω.1).fs (m.opening ω.1) := by
  let b := m.visit n ω (a,s)
  exact (m.book.atIndex b.1).gate_families b.1.2.1 b.2.1

theorem same_columns (ω : m.Grid n) (a s b t : Fin (2^128)) :
    (m.gates n ω a s).Δ = (m.gates n ω b t).Δ ∧
    (m.gates n ω a s).fams = (m.gates n ω b t).fams ∧
    (m.gates n ω a s).bg = (m.gates n ω b t).bg := by
  exact ⟨(m.hΔ n ω a s).trans (m.hΔ n ω b t).symm,
    (m.same_families n ω a s).trans (m.same_families n ω b t).symm,rfl⟩

theorem same_prescribed (ω : m.Grid n) (a s b t : Fin (2^128)) :
    let F := (m.data ω.1).fs (m.opening ω.1)
    ∀ q c, gateAt F q = some c → (F c.1).Presc c.2 →
      (m.gates n ω a s).T q = (m.gates n ω b t).T q := by
  have left : TableWord (m.gates n ω a s).fams (m.gates n ω a s).T :=
    (m.gates n ω a s).place.2.1
  have right : TableWord (m.gates n ω b t).fams (m.gates n ω b t).T :=
    (m.gates n ω b t).place.2.1
  rw [m.same_families n ω a s] at left
  rw [m.same_families n ω b t] at right
  intro F q c hit marked
  exact (left q c hit marked).trans (right q c hit marked).symm

#print axioms same_families
#print axioms same_columns
#print axioms same_prescribed
end Uniform2752.Reader.Prep.Measure.Common
