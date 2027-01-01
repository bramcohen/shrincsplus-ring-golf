import ReaderMeasureOwnerNeed2752

open ShrincsGolf RiscvZkvm.Rv64 Alias29.Shortage Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert
open Uniform2752.Reuse.Mask
open Uniform2752.Reader.Prep.Measure.Owner
open scoped Classical

noncomputable section
set_option autoImplicit false
attribute [local irreducible] layoutDeep

namespace Ready2752.LocalOwnerReplace

variable {D : Finset Query} (R : MachineState → ℕ → Prop)
    (E : P → Query → Prop) (p : P) (s : MachineState)

def focus (E : P → Query → Prop) (p : P) (z : Row D p) : Row D p := fun j =>
  if E p ((layoutDeep D).leaf.block p j).val then z j else 0

def localHash (x : D → Ans) : Hash :=
  extend (D := D) p (focus (D := D) E p
    (fun j => x ((layoutDeep D).leaf.block p j)))

def localNeed (x : D → Ans) (d : D) : Prop :=
  (∃ j, (layoutDeep D).leaf.block p j = d) ∧ E p d.val ∧
    touched R (localHash E p x) s d.val

theorem checked
  (x y : D → Ans)
    (agree : ∀ d, localNeed R E p s x d → x d = y d) :
    (first R (localHash E p x) s ↔ first R (localHash E p y) s) ∧
    localNeed R E p s x = localNeed R E p s y := by
  have keep : Retained R (localHash E p x) (localHash E p y) s := by
    intro i live q hq
    unfold localHash
    by_cases mem : ∃ j, ((layoutDeep D).leaf.block p j).val = q
    · obtain ⟨j, rfl⟩ := mem
      rw [on_row, on_row]
      unfold focus
      by_cases hE : E p ((layoutDeep D).leaf.block p j).val
      · simp only [if_pos hE]
        exact agree ((layoutDeep D).leaf.block p j) ⟨⟨j, rfl⟩, hE, i, live, hq⟩
      · simp only [if_neg hE]
    · rw [extend, dif_neg mem, extend, dif_neg mem]
  refine ⟨first_retained R keep, ?_⟩
  funext d
  unfold localNeed
  rw [touched_eq R keep]

end Ready2752.LocalOwnerReplace

#print axioms Ready2752.LocalOwnerReplace.checked
end
