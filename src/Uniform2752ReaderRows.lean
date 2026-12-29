import Uniform2752MaskOwnerWitness

/-!
# The four reader rows from restricted readings (R1, structural part)

ReaderAssembly §2. The rows are constant in the raw table and the secret (fixed endpoints).
Every table-dependent quantity is a function of the table **restricted** to the row's higher set,
so `enabled_hi`, `e_hi`, `t_hi` and `nb_F` hold by definition.

`RowData D` collects the machine-level inputs:
* `TI`: tree inputs (tree number, leaf triples, judge address, incoming carry, fixed controls);
* `eTop eSuf eBr`: the tagged input at an address read from `y` on the higher set (`none` is the
  disjoint disabled tag);
* `zTop zSuf zBr`: the enabled pairs of input and whole block witnessing a completed zero return in a
  successful sign (earlier paid visits included);
* `CT`, `carry0`: the incoming owner carry read on `upperHiLeaf`;
* `exitOne p c b`: the isolated owner routine at `p` with carry `c` on the normalized block `b` has a
  finite first exit with return one.

`rowsOf R` gives `Ut Us Ub Uo`. Only `enabled := (e a y).isSome` with `e` read through the
restriction is used, and the zeros carry only `some` tags, so at a disabled address `W` is false
whatever the block. The concrete machine instance of `RowData` is the remaining R1 work.
-/
set_option autoImplicit false

namespace Uniform2752.Reader.Rows
open Uniform2752.Reuse.Mask
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolf Finset
open Short2755.Primary.RootGame.FitsCert
noncomputable section

variable {D : Finset Query}

/-- The machine-level inputs of the four rows over `layoutDeep D`. -/
structure RowData (D : Finset Query) where
  TI : Type
  eTop : (upperHiTop (layoutDeep D) → Ans) → Fin 412 → Option TI
  eSuf : (upperHiSuffix (layoutDeep D) → Ans) → Tail → Option TI
  eBr : (upperHiBranch (layoutDeep D) → Ans) → Branch → Option TI
  zTop : ∀ t : Fin 412, Set (TI × ((layoutDeep D).top.J t → Ans))
  zSuf : ∀ s : Tail, Set (TI × ((layoutDeep D).suffix.J s → Ans))
  zBr : ∀ b : Branch, Set (TI × ((layoutDeep D).branch.J b → Ans))
  CT : Type
  carry0 : (upperHiLeaf (layoutDeep D) → Ans) → P → CT
  exitOne : ∀ p : P, CT → ((layoutDeep D).leaf.J p → Ans) → Prop

/-- Restriction of a table to a set of cells. -/
def restrict (S : Set D) (y : D → Ans) : S → Ans := fun d => y d

theorem restrict_eq {S : Set D} {y y' : D → Ans} (h : ∀ d ∈ S, y d = y' d) :
    restrict S y = restrict S y' :=
  funext fun d => h d d.2

/-- An upper row from a restricted input reading and a zero set. -/
def upperRow {A : Type} (R : RowLayout D A) (Hi : Set D) (TI : Type)
    (eR : (Hi → Ans) → A → Option TI) (z : ∀ a, Set (TI × (R.J a → Ans))) : UpperRow R Hi where
  E := Option TI
  enabled a y := (eR (restrict Hi y) a).isSome
  e a y := eR (restrict Hi y) a
  zeros a := {p | ∃ e, p.1 = some e ∧ (e, p.2) ∈ z a}
  enabled_hi a y y' h := by rw [restrict_eq h]
  e_hi a y y' h := by rw [restrict_eq h]

/-- At a disabled address the row's W* is false at every table. -/
theorem upperRow_W_disabled {A : Type} (R : RowLayout D A) (Hi : Set D) (TI : Type)
    (eR : (Hi → Ans) → A → Option TI) (z : ∀ a, Set (TI × (R.J a → Ans))) (a : A) (y : D → Ans)
    (h : eR (restrict Hi y) a = none) : ¬ (upperRow R Hi TI eR z).W a y := by
  rintro ⟨he, _⟩
  simp [upperRow, h] at he

/-- W* at an enabled address: the tagged input with the whole block is a zero witness. -/
theorem upperRow_W_iff {A : Type} (R : RowLayout D A) (Hi : Set D) (TI : Type)
    (eR : (Hi → Ans) → A → Option TI) (z : ∀ a, Set (TI × (R.J a → Ans))) (a : A) (y : D → Ans) :
    (upperRow R Hi TI eR z).W a y ↔
      ∃ e, eR (restrict Hi y) a = some e ∧ (e, fun j => y (R.block a j)) ∈ z a := by
  unfold UpperRow.W
  simp only [upperRow]
  constructor
  · rintro ⟨_, e, he, hz⟩; exact ⟨e, he, hz⟩
  · rintro ⟨e, he, hz⟩; exact ⟨by simp [he], e, he, hz⟩

variable (R : RowData D)

def Ut : UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)) :=
  upperRow _ _ R.TI R.eTop R.zTop
def Us : UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)) :=
  upperRow _ _ R.TI R.eSuf R.zSuf
def Ub : UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)) :=
  upperRow _ _ R.TI R.eBr R.zBr

/-- The owner row: tag `(p, carry)`, normalized block tagged by its owner, exit only on matching tags. -/
def Uo : OwnerRow (layoutDeep D) where
  T := P × R.CT
  N := Σ p : P, ((layoutDeep D).leaf.J p → Ans)
  t p y := (p, R.carry0 (restrict _ y) p)
  nb p y := ⟨p, fun j => y ((layoutDeep D).leaf.block p j)⟩
  exitOne tc nb := ∃ h : nb.1 = tc.1, R.exitOne tc.1 tc.2 (h ▸ nb.2)
  t_hi p y y' h := by simp only [restrict_eq h]
  nb_F p y y' h := by
    have : (fun j => y ((layoutDeep D).leaf.block p j)) =
        fun j => y' ((layoutDeep D).leaf.block p j) :=
      funext fun j => h _ ((layoutDeep D).leaf.own p j)
    simp only [this]

/-- The owner W* is the absence of an exit with return one on the actual normalized block. -/
theorem Uo_W_iff (p : P) (y : D → Ans) :
    (Uo R).W p y ↔ ¬ R.exitOne p (R.carry0 (restrict _ y) p)
      (fun j => y ((layoutDeep D).leaf.block p j)) := by
  unfold OwnerRow.W Uo
  exact ⟨fun h hx => h ⟨rfl, hx⟩, fun h ⟨_, hx⟩ => h hx⟩

#print axioms Uo_W_iff
#print axioms upperRow_W_iff
end
end Uniform2752.Reader.Rows
