import ReaderMeasureReturn2752
import ReaderMeasureDescent2752

/-! The zero-extended normalized owner row. See ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Shortage Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert
open Uniform2752.CountScreen (newCT)
open Uniform2752.Reuse.Mask
open Uniform2752.Reuse.Mask.LogRows (Calls ownerCarry)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 2300000
attribute [local irreducible] layoutDeep

variable {D : Finset Query}
abbrev Row (D : Finset Query) (p : P) := (layoutDeep D).leaf.J p → Ans

def extend (p : P) (x : Row D p) : Hash := fun q =>
  if h : ∃ j, ((layoutDeep D).leaf.block p j).val = q then x h.choose else 0

theorem on_row (p : P) (x : Row D p) (j : (layoutDeep D).leaf.J p) :
    extend p x ((layoutDeep D).leaf.block p j).val = x j := by
  have h : ∃ k, ((layoutDeep D).leaf.block p k).val = ((layoutDeep D).leaf.block p j).val :=
    ⟨j,rfl⟩
  rw [extend,dif_pos h,((layoutDeep D).leaf.block p).injective (Subtype.ext h.choose_spec)]

variable {p : P} {x y : Row D p} {s : MachineState} {i : ℕ}

def Letters (x y : Row D p) (s : MachineState) (i : ℕ) :=
  ∀ j, ((layoutDeep D).leaf.block p j).val ∈ reads (extend p x) s i → x j = y j

theorem Letters.same (h : Letters x y s i) :
    ∀ q ∈ reads (extend p x) s i, extend p x q = extend p y q := by
  intro q hq
  by_cases mem : ∃ j, ((layoutDeep D).leaf.block p j).val = q
  · obtain ⟨j,rfl⟩ := mem
    rw [on_row,on_row,h _ hq]
  · rw [extend,dif_neg mem,extend,dif_neg mem]

variable (R : MachineState → ℕ → Prop)

def Fixed (x y : Row D p) (s : MachineState) : Prop :=
  (∃ i, At R (extend p x) s i ∧ ∀ j ≤ i, Letters x y s j) ∨
    (∀ j, Letters x y s j)

theorem Fixed.result (h : Fixed R x y s) :
    first R (extend p x) s ↔ first R (extend p y) s := by
  apply first_iff
  rcases h with ⟨i,win,letters⟩ | letters
  · exact .inl ⟨i,win,fun j hj => (letters j hj).same⟩
  · exact .inr fun j => (letters j).same

variable (entry : P → Fin (newCT 0) → MachineState) (C : Calls D)

def normalized : Calls D :=
  { C with ownerExitOne := fun p k z => first R (extend p z) (entry p k) }

theorem exit_eq (k : Fin (newCT 0)) (h : Fixed R x y (entry p k)) :
    (normalized R entry C).ownerExitOne p k x ↔ (normalized R entry C).ownerExitOne p k y :=
  Fixed.result R h

#print axioms on_row
#print axioms Letters.same
#print axioms Fixed.result
#print axioms exit_eq
end
end Uniform2752.Reader.Prep.Measure.Owner
