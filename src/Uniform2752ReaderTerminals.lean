import Uniform2752ReaderProjections

/-! The judge retains its carry and selected rank through all 128070
admissible copies. The key test retains a public-key residue and leaves
the sum digit unrestricted. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open Uniform2754.Menu (Answer)
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

def judgeMark (rank carry ct nx : ℕ) (w : Answer) : Prop :=
  ∃ t : Fin 128070, w.val % 2^144 = rank + (carry + t.val * ct) * nx

theorem judge_fits (rank carry ct nx : ℕ) : FitsRow 5 (judgeMark rank carry ct nx) := by
  let p := judgeMark rank carry ct nx
  let copy (w : Answer) : Fin 128070 := if h : p w then h.choose else 0
  have read (w : Answer) (h : p w) :
      w.val % 2^144 = rank + (carry + (copy w).val * ct) * nx := by
    rw [show copy w = h.choose from dif_pos h]
    exact h.choose_spec
  let f (w : Answer) : Fin (2^112) × Fin 128070 :=
    (⟨w.val / 2^144, by have := w.isLt; omega⟩, copy w)
  refine FitsRow.inject _ f ?_ ?_
  · intro x y hx hy eq
    have hi := congrArg (fun a => a.1.val) eq
    have lo := read x hx
    rw [show copy x = copy y from congrArg Prod.snd eq, ← read y hy] at lo
    change x.val / 2^144 = y.val / 2^144 at hi
    apply Fin.ext
    omega
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    decide +kernel

def keyMark (pk : ℕ) (w : Answer) : Prop := w.val % (2^128 / 5) = pk / 5

theorem key_fits (pk : ℕ) : FitsRow 13 (keyMark pk) := by
  let f (w : Answer) : Fin (5*2^128+6) :=
    ⟨w.val / (2^128 / 5), by have := w.isLt; omega⟩
  refine FitsRow.inject _ f ?_ ?_
  · intro x y hx hy e
    simp only [keyMark, f, Fin.mk.injEq] at hx hy e
    apply Fin.ext
    omega
  · rw [Fintype.card_fin]
    decide +kernel

end
end Uniform2754.Compiler.Tape.ReaderService
