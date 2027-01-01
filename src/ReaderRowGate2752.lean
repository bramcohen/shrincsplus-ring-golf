import ReaderMeasureMean2752

/-! # Common gates on the uniform reference rows (`9.1.1.1`)

Formalizes `docs/reduction/RowGate2752.md`:
* `Common.row_families`: `(m.atCell n ω a s).fams = (m.data ω.1.1).fs (m.opening ω.1.1)`.
* `Common.row_bg`: `(m.atCell n ω a s).bg = (m.data ω.1.1).bg (m.plan ω.1.1) (m.options ω.1.1)`.
* `Common.row_columns`: `Δ`, `fams`, and `bg` of `m.atCell n ω a s` depend only on the exterior
  row `ω` and are identical across all columns `(a, s)` and `(b, t)` without projecting a key.
* `Common.usable_columns`: `hΔ` and `hk` on any usable subtype `{r // Us r}`.
-/

namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Alias29.Shortage Finset
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (key)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 550

namespace Common
variable {d : Draw} {V : Type} (m : Common d V) (n : ℕ)

/-- Column-independent families at row `ω` (`RowGate2752.md`, `9.1.1.1`). -/
theorem row_families (ω : m.Rows n) (a s : Fin (2^128)) :
    (m.atCell n ω a s).fams = (m.data ω.1.1).fs (m.opening ω.1.1) := by
  let z := m.book.space.cell n ω (a, s)
  have he : z.1.1 = ω.1.1 := congrArg Prod.fst (m.book.space.location n ω (a, s)).1
  exact ((m.book.atIndex z.1).gate_families z.1.2.1 z.2.1).trans
    (congrArg (fun i => (m.data i).fs (m.opening i)) he)

/-- Column-independent background at row `ω` (`RowGate2752.md`, `9.1.1.1`). -/
theorem row_bg (ω : m.Rows n) (a s : Fin (2^128)) :
    (m.atCell n ω a s).bg = (m.data ω.1.1).bg (m.plan ω.1.1) (m.options ω.1.1) := by
  have he : (m.book.space.cell n ω (a, s)).1.1 = ω.1.1 :=
    congrArg Prod.fst (m.book.space.location n ω (a, s)).1
  exact congrArg (fun i => (m.data i).bg (m.plan i) (m.options i)) he

/-- Common layer, families, and background across any two columns on row `ω` (`9.1.1.1`). -/
theorem row_columns (ω : m.Rows n) (a s b t : Fin (2^128)) :
    (m.atCell n ω a s).Δ = (m.atCell n ω b t).Δ ∧
    (m.atCell n ω a s).fams = (m.atCell n ω b t).fams ∧
    (m.atCell n ω a s).bg = (m.atCell n ω b t).bg :=
  ⟨(m.cell_layer n ω a s).trans (m.cell_layer n ω b t).symm,
   (m.row_families n ω a s).trans (m.row_families n ω b t).symm,
   (m.row_bg n ω a s).trans (m.row_bg n ω b t).symm⟩

/-- `hΔ` and `hk` on any usable subtype `{r // Us r}` (`RowGate2752.md`, `9.1.1.1`). -/
theorem usable_columns (Us : m.Rows n → Prop)
    (ω : {r // Us r}) (a s : Fin (2^128)) :
    (m.atCell n ω.val a s).Δ = m.delta n ω.val ∧
    (m.atCell n ω.val a s).sk = key a s :=
  ⟨m.cell_layer n ω.val a s, m.cell_key n ω.val a s⟩

#print axioms row_families
#print axioms row_bg
#print axioms row_columns
#print axioms usable_columns
end Common

end
end Uniform2752.Reader.Prep.Measure
