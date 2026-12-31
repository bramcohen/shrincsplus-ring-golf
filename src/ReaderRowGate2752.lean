import ReaderMeasureMean2752

namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Alias29.Shortage
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 550

namespace Common
variable {d : Draw} {V : Type} (m : Common d V) (n : ℕ)

theorem row_families (ω : m.Rows n) (a s : Fin (2^128)) :
    (m.atCell n ω a s).fams = (m.data ω.1.1).fs (m.opening ω.1.1) := by
  let z := m.book.space.cell n ω (a,s)
  refine ((m.book.atIndex z.1).gate_families z.1.2.1 z.2.1).trans ?_
  exact congrArg (fun e : m.book.space.Exterior n =>
    (m.data e.1).fs (m.opening e.1)) (m.book.space.location n ω (a,s)).1

theorem row_columns (ω : m.Rows n) (a s b t : Fin (2^128)) :
    (m.atCell n ω a s).Δ = (m.atCell n ω b t).Δ ∧
    (m.atCell n ω a s).fams = (m.atCell n ω b t).fams ∧
    (m.atCell n ω a s).bg = (m.atCell n ω b t).bg := by
  have bg (i j : Fin (2^128)) : (m.atCell n ω i j).bg =
      (m.data ω.1.1).bg (m.plan ω.1.1) (m.options ω.1.1) :=
    congrArg (fun e : m.book.space.Exterior n =>
      (m.data e.1).bg (m.plan e.1) (m.options e.1)) (m.book.space.location n ω (i,j)).1
  exact ⟨(m.cell_layer n ω a s).trans (m.cell_layer n ω b t).symm,
    (m.row_families n ω a s).trans (m.row_families n ω b t).symm,
    (bg a s).trans (bg b t).symm⟩

theorem usable_columns (Us : m.Rows n → Prop)
    (ω : {r // Us r}) (a s : Fin (2^128)) :
    (m.atCell n ω.val a s).Δ = m.delta n ω.val ∧
    (m.atCell n ω.val a s).sk = key a s :=
  ⟨m.cell_layer n ω.val a s,m.cell_key n ω.val a s⟩

#print axioms row_families
#print axioms row_columns
#print axioms usable_columns
end Common
end Uniform2752.Reader.Prep.Measure
