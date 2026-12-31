import VerificationPathSlots
import VerificationStages

/-! Build the five path stages of §3.4 from one local segment per slot.
An image supplies the invariant and ordinary-cycle charge at each index.
It may reject or fault before any slot or during any step. -/

namespace Alias29.U2752.PathSlots
open ShrincsGolf.Riscv VerifyStages
set_option autoImplicit false

def column (col : Nat) : Fin 2 :=
  ⟨VerifyPlan.short 1 col, Nat.lt_succ_of_le (VerifyPlan.coupled col 0).2.1⟩

def rowFlag (row : Nat) : Fin 2 :=
  ⟨VerifyPlan.short 3 row, Nat.lt_succ_of_le (VerifyPlan.coupled 0 row).2.2⟩

def shallow (a b : Fin 2) (i : Fin 4) : Nat :=
  [0, a.val, 0, b.val].getD i.val 0

/-- A block per slot leaves this much of the path allowance for the
remaining work. In particular HT3 has two blocks left, even when short. -/
def extra (g : Fin 5) : Nat := [0, 1, 1, 1, 2].getD g.val 0

theorem path_allowance : ∀ (a b : Fin 2) (i : Fin 4),
    count a b i.succ + extra i.succ = VerifyPlan.depth i (shallow a b i) := by
  decide +kernel

theorem root_allowance (col row : Nat) :
    count (column col) (rowFlag row) 0 + extra 0 = VerifyPlan.root col row := by
  rw [(VerifyPlan.coupled col row).1]
  rfl

variable {a b : Fin 2} {g : Fin 5} {image : Image} {A B : Boundary}

/-- The invariant is indexed by the *global* slot cursor. The final
cursor may equal 36. Only the slot readers receive indices in Fin 36. -/
structure Walk (image : Image) (a b : Fin 2) (g : Fin 5) (A B : Boundary) where
  inv : Nat → Boundary
  cost : Nat → Nat
  start : ∀ s, A s → inv (first a b g) s
  step : ∀ j : Fin (count a b g),
    let k := (address (a := a) (b := b) ⟨g, j⟩).val
    ∀ s, inv k s → Segment image (inv (k+1)) s 1 (cost k)
  finish : Stage image (inv (first a b g + count a b g)) B (extra g)

namespace Walk

variable (w : Walk image a b g A B)

def spent (n : Nat) := ((List.range' (first a b g) n).map w.cost).sum

theorem prefix_run (n : Nat) (h : n ≤ count a b g) :
    ∀ s, A s → Segment image (w.inv (first a b g + n)) s n (w.spent n) := by
  induction n with
  | zero =>
    intro s hs
    exact .next (w.start s hs)
  | succ n ih =>
    intro s hs
    have total : w.spent (n+1) = w.spent n + w.cost (first a b g + n) := by
      rw [spent, List.range'_1_concat, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      rfl
    rw [total, ← Nat.add_assoc]
    exact (ih (Nat.le_of_succ_le h) s hs).bind (w.step ⟨n, h⟩)

/-- On a stopped branch Segment.bind retains the prefix cost and
requires no evidence for the skipped suffix. -/
def stage (limit : Nat) (h : count a b g + extra g = limit) :
    Stage image A B limit where
  blocks := count a b g + w.finish.blocks
  ordinary := w.spent (count a b g) + w.finish.ordinary
  fits := (Nat.add_le_add_left w.finish.fits _).trans_eq h
  run s hs := (w.prefix_run _ le_rfl s hs).bind w.finish.run

def root {col row : Nat} (x : Walk image (column col) (rowFlag row) 0 A B) :
    Stage image A B (VerifyPlan.root col row) :=
  x.stage _ (root_allowance col row)

def layerPath {i : Fin 4} (x : Walk image a b i.succ A B) :
    Stage image A B (VerifyPlan.depth i (shallow a b i)) :=
  x.stage _ (path_allowance a b i)

end Walk

#print axioms path_allowance
#print axioms root_allowance
#print axioms Walk.prefix_run
#print axioms Walk.root
#print axioms Walk.layerPath
end Alias29.U2752.PathSlots

-- rss41002
