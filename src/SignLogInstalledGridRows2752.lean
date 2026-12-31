import SignLogRowCarry2752
import Uniform2752GiveUpRates

/-! Reads of an installed capped row and the visible salt window.
See docs/reduction/SignLogInstalledGrid2752.md. -/
namespace Uniform2752.GiveUp.LogRows
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.SignRetry
open Alias29.Shortage (Ans)
open Uniform2752.Digest (Place)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000
attribute [local irreducible] seed stream message

variable {D : Finset Query} {i : Fin 4} {p : Place}
  (s : MachineState) (n : ℕ) (u : D → Ans) (tape : Fin (2^25) → Ans)
  (v : R D i.val p → Ans)

private theorem readD (e : D) : extend D ∅ u e.val = u e := by
  unfold extend
  rw [dif_pos e.property] <;> rfl

theorem oracle_row (j : R D i.val p) :
    oracleAt (i := i) (p := p) s n u tape v j.val.val = v j := by
  let y := (place (R D i.val p)).install u v
  have vis := Refresh.prefix_visible (N := 2^25) (by decide) s n (y,tape)
  refine (vis.outside j.val.val (noMsgR s i.val p _ j.property)).trans ?_
  exact (readD y j.val).trans ((place (R D i.val p)).fresh u v j)

theorem oracle_other (e : D) (ne : e ∉ R D i.val p)
    (off : e.val ∉ Set.range (message s)) :
    oracleAt (i := i) (p := p) s n u tape v e.val = u e := by
  have away : outside D i p e.val := by
    intro j eq
    exact ne ((Subtype.ext eq : j.val = e) ▸ j.property)
  let y := (place (R D i.val p)).install u v
  have vis := Refresh.prefix_visible (N := 2^25) (by decide) s n (y,tape)
  exact (vis.outside e.val off).trans ((extend_out u v away).trans (readD u e))

theorem oracle_row_iff (h : Hash) :
    (∀ j : R D i.val p, oracleAt (i := i) (p := p) s n u tape v j.val.val = h j.val.val) ↔
      v = fun j => h j.val.val := by
  constructor
  · intro eq
    funext j
    exact (oracle_row (i := i) (p := p) s n u tape v j).symm.trans (eq j)
  · rintro rfl j
    exact oracle_row (i := i) (p := p) s n u tape _ j

/-- The outside of the current message family and every exposed salt. -/
structure ReadsGrid (s : MachineState) (D : Finset Query) (n : ℕ) (h g : Hash) : Prop where
  outside : ∀ e : D, e.val ∉ Set.range (message s) → g e.val = h e.val
  salt : ∀ j : Fin (2^25), j.val < 2^25 - n → g (index s h j.val) = h (index s h j.val)

def gridTape (h : Hash) (j : Fin (2^25)) : Ans := h (index s h j.val)

attribute [local irreducible] index

/-- Transport a read through seed equality before specializing to the finite table. -/
private theorem read_index (h k : Hash) (i : ℕ) (word : h (seed s) = k (seed s)) :
    index s h i = index s k i := by
  rw [index,index,word]

private theorem visible_grid (h g : Hash) (hs : seed s ∈ D)
    {x : Refresh.Env D (2^25)} (eq : ∀ e : D, x.1 e = h e.val)
    (tape_eq : x.2 = gridTape s h) (vis : Refresh.Visible s n x g) :
    ReadsGrid s D n h g := by
  have onD (e : D) : extend D ∅ x.1 e.val = h e.val := (readD x.1 e).trans (eq e)
  refine ⟨fun e off => (vis.outside e.val off).trans (onD e), ?_⟩
  intro j lt
  have word : h (seed s) = extend D ∅ x.1 (seed s) := (onD ⟨_,hs⟩).symm
  rw [read_index s h (extend D ∅ x.1) j.val word]
  have seen := vis.salt j lt
  rw [tape_eq,gridTape] at seen
  exact seen

theorem retry_grid (h : Hash) (hs : seed s ∈ D) :
    ReadsGrid s D n h (RetryPrefix.table s ((fun e : D => h e.val),gridTape s h)) :=
  visible_grid s n h _ hs (x := ((fun e : D => h e.val),gridTape s h)) (fun _ => rfl) rfl
    (table_visible (s := s) (by decide) n _)

theorem installed_grid (h : Hash) (hs : seed s ∈ D) (k : Fin 4) (q : Place) :
    ReadsGrid s D n h (oracleAt (i := k) (p := q) s n
      (fun e : D => h e.val) (gridTape s h) (fun j => h j.val.val)) := by
  let a : D → Ans := fun e => h e.val
  let b : R D k.val q → Ans := fun j => h j.val.val
  let J := R D k.val q
  let y := (place J).install a b
  have eq : ∀ e : D, y e = h e.val := by
    intro e
    by_cases mem : e ∈ J
    · exact (place J).fresh a b ⟨e,mem⟩
    · have away : ¬ ∃ j, (place J).pick a j = e := by
        rintro ⟨j,rfl⟩
        exact mem j.property
      exact dif_neg away
  exact visible_grid s n h _ hs (x := (y,gridTape s h)) eq rfl
    (Refresh.prefix_visible (N := 2^25) (by decide) s n (y,gridTape s h))

#print axioms oracle_row
#print axioms oracle_other
#print axioms oracle_row_iff
#print axioms read_index
#print axioms visible_grid
#print axioms retry_grid
#print axioms installed_grid
end
end Uniform2752.GiveUp.LogRows
