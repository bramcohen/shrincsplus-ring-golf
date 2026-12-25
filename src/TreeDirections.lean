import Alt131
import VerificationPathStages

/-! Directions of the four hypertree paths. Each deep pair occupies one
position of the complete row. Each shallow leaf occupies one position
of that same row. The wire stops one or two edges below the root. -/

namespace Alias29.U2752.TreeDirections
set_option autoImplicit false

/-- On a deep path, begin at the leaf. On a shallow path, skip the
second positions of the preceding pairs. -/
def index (i : Fin 4) (p : Nat) : Nat :=
  let d := Cycles.deep i.val
  if 2*d ≤ p then d + (p - 2*d) else p

/-- Number of sibling slots, excluding the final top work. -/
def count (i : Fin 4) (p : Nat) :=
  VerifyPlan.depth i (VerifyPlan.short i p) - PathSlots.extra i.succ

def current (i : Fin 4) (p k : Nat) := index i p / 2^k
def side (i : Fin 4) (p k : Nat) := current i p k % 2
def top (i : Fin 4) (p : Nat) := current i p (count i p)

/-- Position in the complete row after the optional first merge. -/
def row (i : Fin 4) (p : Nat) :=
  if 2 * Cycles.deep i.val ≤ p then p - Cycles.deep i.val else p / 2

def firstEdge (i : Fin 4) (p : Nat) := 1 - VerifyPlan.short i p

theorem geometry : ∀ i : Fin 4,
    Alt131.N i.val = Cycles.deep i.val + 2^Cycles.h i.val ∧
    Alt131.deep i.val = 2 * Cycles.deep i.val ∧
    Cycles.deep i.val ≤ 2^Cycles.h i.val ∧
    Cycles.deep i.val % 2 = 0 ∧
    PathSlots.extra i.succ ≤ Cycles.h i.val ∧
    Alt131.N i.val ≤ 992 := by decide +kernel

theorem slots (i : Fin 4) {p : Nat} (hp : p < Alt131.N i.val) (a b : Fin 2)
    (ha : i = 1 → a.val = VerifyPlan.short 1 p)
    (hb : i = 3 → b.val = VerifyPlan.short 3 p) :
    count i p = PathSlots.count a b i.succ := by
  have e : VerifyPlan.short i p = PathSlots.shallow a b i := by
    fin_cases i
    · change p < 512 at hp
      change (if 512 ≤ p then 1 else 0) = 0
      exact if_neg (Nat.not_le.mpr hp)
    · exact (ha rfl).symm
    · change p < 512 at hp
      change (if 512 ≤ p then 1 else 0) = 0
      exact if_neg (Nat.not_le.mpr hp)
    · exact (hb rfl).symm
  rw [count, e, ← PathSlots.path_allowance, Nat.add_sub_cancel]

theorem count_range (i : Fin 4) (p : Nat) : 6 ≤ count i p ∧ count i p ≤ 9 := by
  have h : ∀ (j : Fin 4) (b : Fin 2),
      6 ≤ VerifyPlan.depth j b.val - PathSlots.extra j.succ ∧
      VerifyPlan.depth j b.val - PathSlots.extra j.succ ≤ 9 := by decide
  unfold count VerifyPlan.short
  split
  · exact h i 1
  · exact h i 0

theorem cases_of_position (i : Fin 4) (p : Nat) :
    (p < 2 * Cycles.deep i.val ∧ index i p = p ∧ firstEdge i p = 1 ∧ row i p = p / 2) ∨
    (2 * Cycles.deep i.val ≤ p ∧ index i p = p - Cycles.deep i.val ∧
      firstEdge i p = 0 ∧ row i p = index i p) := by
  by_cases h : 2 * Cycles.deep i.val ≤ p
  · right
    simp [index, firstEdge, row, VerifyPlan.short, h]
    omega
  · left
    simp [index, firstEdge, row, VerifyPlan.short, h, Nat.lt_of_not_ge h]

theorem row_lt (i : Fin 4) {p : Nat} (hp : p < Alt131.N i.val) :
    row i p < 2^Cycles.h i.val := by
  obtain ⟨_, _, _, _, _, _⟩ := geometry i
  unfold row
  split <;> omega

theorem index_le (i : Fin 4) (p : Nat) : index i p ≤ p := by
  rcases cases_of_position i p with h | h <;> omega

theorem first_side (i : Fin 4) (p : Nat) : side i p 0 = p % 2 := by
  have even := (geometry i).2.2.2.1
  simp only [side, current, pow_zero, Nat.div_one]
  rcases cases_of_position i p with h | h <;> omega

theorem next (i : Fin 4) (p k : Nat) : current i p (k+1) = current i p k / 2 := by
  rw [current, current, pow_succ, Nat.div_div_eq_div_mul]

theorem direction (i : Fin 4) (p k : Nat) :
    side i p k = 1 ↔ (index i p).testBit k = true := by
  simp [side, current, Nat.testBit_eq_decide_div_mod_eq]

/-- After one edge for a deep leaf, or none for a shallow leaf,
the remaining directions are precisely the bits of the row index. -/
theorem after_first (i : Fin 4) (p k : Nat) :
    current i p (firstEdge i p + k) = row i p / 2^k := by
  have e : current i p (firstEdge i p) = row i p := by
    rcases cases_of_position i p with h | h
    · rw [current, h.2.1, h.2.2.1, h.2.2.2]
      rfl
    · rw [current, h.2.2.1, h.2.2.2, pow_zero, Nat.div_one]
  rw [current, pow_add, ← Nat.div_div_eq_div_mul, ← e]
  rfl

theorem length (i : Fin 4) (p : Nat) :
    count i p = firstEdge i p + (Cycles.h i.val - PathSlots.extra i.succ) := by
  have := (geometry i).2.2.2.2.1
  unfold count firstEdge VerifyPlan.depth VerifyPlan.short
  split <;> omega

theorem top_eq (i : Fin 4) (p : Nat) :
    top i p = row i p / 2^(Cycles.h i.val - PathSlots.extra i.succ) := by
  rw [top, length, after_first]

theorem top_lt (i : Fin 4) {p : Nat} (hp : p < Alt131.N i.val) :
    top i p < 2^PathSlots.extra i.succ := by
  rw [top_eq, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
    Nat.add_sub_of_le (geometry i).2.2.2.2.1]
  exact row_lt i hp

/-- The low bits and the final top index reconstruct the compact position. -/
theorem reassemble (i : Fin 4) (p : Nat) :
    index i p % 2^count i p + 2^count i p * top i p = index i p :=
  Nat.mod_add_div _ _

#print axioms geometry
#print axioms slots
#print axioms count_range
#print axioms cases_of_position
#print axioms row_lt
#print axioms index_le
#print axioms first_side
#print axioms next
#print axioms direction
#print axioms after_first
#print axioms length
#print axioms top_eq
#print axioms top_lt
#print axioms reassemble
end Alias29.U2752.TreeDirections
