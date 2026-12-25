import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
set_option autoImplicit false
/-! The screened predicate of CHECKLIST 1.3a ("local-width start count at most 2 at all selectors,
signer and key selection only"; "the screened predicate defined in Lean (the 'at most two local
tops' conjunct exists only in notes and script)").

Parametric form: a finite family indexed by `s : Finset ι`, a local value `val i` and a local top
`top i` (the width of the position less one) for each index. A *local top* is an index whose value
equals its own top. `Screened s val top` is the conjunct "at most two local tops".

Not stated here (the checklist wording does not fix it): the other conjuncts of the screen (the
`Fold.FoldOK` side of `skipOK_iff`), what "start count" and "all selectors" range over, and which
family of indices a given layer uses. -/
namespace Uniform2754.Screened
open Finset

variable {ι : Type} [DecidableEq ι]

/-- The local tops of the family `s`: indices whose value sits at their own top. -/
def tops (s : Finset ι) (val top : ι → ℕ) : Finset ι :=
  s.filter fun i => val i = top i

/-- The top-count of the family. -/
def topCount (s : Finset ι) (val top : ι → ℕ) : ℕ :=
  (tops s val top).card

/-- "At most two local tops", as a decidable proposition. -/
def Screened (s : Finset ι) (val top : ι → ℕ) : Prop :=
  topCount s val top ≤ 2

instance (s : Finset ι) (val top : ι → ℕ) : Decidable (Screened s val top) :=
  inferInstanceAs (Decidable (topCount s val top ≤ 2))

theorem mem_tops {s : Finset ι} {val top : ι → ℕ} {i : ι} :
    i ∈ tops s val top ↔ i ∈ s ∧ val i = top i := by
  unfold tops
  rw [mem_filter]

/-- Sub-families have fewer local tops. -/
theorem tops_mono {s t : Finset ι} (h : t ⊆ s) (val top : ι → ℕ) :
    tops t val top ⊆ tops s val top := by
  intro i hi
  rw [mem_tops] at hi ⊢
  exact ⟨h hi.1, hi.2⟩

theorem topCount_mono {s t : Finset ι} (h : t ⊆ s) (val top : ι → ℕ) :
    topCount t val top ≤ topCount s val top :=
  card_le_card (tops_mono h val top)

/-- Monotonicity: a screened family stays screened on every sub-family. -/
theorem Screened.mono {s t : Finset ι} {val top : ι → ℕ} (h : Screened s val top)
    (hts : t ⊆ s) : Screened t val top :=
  Nat.le_trans (topCount_mono hts val top) h

/-- Small instance: five positions, every top equal to 3, values `3,1,3,0,2`: two local tops. -/
example : Screened (range 5) (fun i => [3, 1, 3, 0, 2].getD i 0) (fun _ => 3) := by
  decide

/-- The same family with a third position raised to its top fails the screen. -/
example : ¬ Screened (range 5) (fun i => [3, 3, 3, 0, 2].getD i 0) (fun _ => 3) := by
  decide

end Uniform2754.Screened
