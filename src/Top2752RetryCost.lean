import Top2752ScanBlocks
import HT3FrameRows2752

/-!
# Numerical retry allowances for the 2,752-byte keygen image

`steps n` and `blocks n` are the allowances for `batchDown T n H`, from frame
`n + 1` through 2. The root search is charged separately. The arithmetic uses
the installed frame capacities and the existing block sum `bnd_total`.
The per-frame execution bounds and the simulation remain separate obligations.
-/

namespace Alias29.U2752.Top.Mem.RetryCost
open Alias29.U2752.HT3.Frames (capacity)
set_option autoImplicit false

/-- Complete the old list using the two child prefixes. -/
def more (j : Nat) : Nat :=
  let X := capacity (2 * j) + capacity (2 * j + 1)
  (2 * (capAt j + X) + 3) * (100 + 8 * X + 7 * capAt j)

/-- Enter the grid, compare all output pairs and finish each row. -/
def grid (j : Nat) : Nat :=
  11 + (8 * capacity (2 * j + 1) + 6) * capacity (2 * j)

/-- Pay for at most one hit per output slot. -/
def hits (j : Nat) : Nat :=
  let c := capAt j
  c * (7 * c + 16 + 14 * c + 58)

/-- Filter the output list and advance to the preceding frame. -/
def finish (j : Nat) : Nat := 8 * capAt j + 10

def join (j : Nat) : Nat := more j + grid j + hits j + finish j

def tipSteps : Nat := 111 * 5 + 4 + 86
def nodeSteps (j : Nat) : Nat := if 412 ≤ j then tipSteps else join j

theorem tip_steps : tipSteps = 645 := rfl

def rootSteps : Nat := (8 * capacity 3 + 6) * capacity 2 + 6

theorem grid_le {j m n : Nat} (hl : m ≤ capacity (2 * j)) (hr : n ≤ capacity (2 * j + 1)) :
    11 + (8 * n + 6) * m ≤ grid j :=
  Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_left 8 hr) le_rfl) hl) 11

theorem root_le {m n : Nat} (hl : m ≤ capacity 2) (hr : n ≤ capacity 3) :
    (8 * n + 6) * m + 6 ≤ rootSteps :=
  Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_left 8 hr) le_rfl) hl) le_rfl

/-- The endpoint `n + 2` is excluded, as in `batchDown_blocks`. -/
def steps (n : Nat) : Nat := ∑ j ∈ Finset.Ico 2 (n + 2), nodeSteps j
def blocks (n : Nat) : Nat := ∑ j ∈ Finset.Ico 2 (n + 2), bnd j

theorem steps_zero : steps 0 = 0 := by simp [steps]
theorem blocks_zero : blocks 0 = 0 := by simp [blocks]

theorem steps_succ (n : Nat) : steps (n + 1) = nodeSteps (n + 2) + steps n := by
  unfold steps
  rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ n + 2)]
  exact Nat.add_comm _ _

theorem blocks_succ (n : Nat) : blocks (n + 1) = bnd (n + 2) + blocks n := by
  unfold blocks
  rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ n + 2)]
  exact Nat.add_comm _ _

theorem steps_join {n : Nat} (hn : n < 410) :
    steps (n + 1) = join (n + 2) + steps n := by
  rw [steps_succ, nodeSteps, if_neg (by omega)]

theorem blocks_join {n : Nat} (hn : n < 410) :
    blocks (n + 1) = 2 * capAt (n + 2) + blocks n := by
  rw [blocks_succ, bnd, if_neg (by omega)]

/-- Split at frame 411, the start of the join loop after the tips. -/
theorem steps_tips (n : Nat) : steps (n + 410) = 645 * n + steps 410 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 410 = n + 410 + 1 by omega, steps_succ, nodeSteps, if_pos (by omega),
      tip_steps, ih]
    omega

theorem blocks_tips (n : Nat) : blocks (n + 410) = 5 * n + blocks 410 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 410 = n + 410 + 1 by omega, blocks_succ, bnd, if_pos (by omega), ih]
    omega

-- Evaluate the four sums by a natural-number recurrence, avoiding reduction
-- of the finite-set representation inside the kernel.
private def subtotal (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => subtotal f n + f (n + 2)

private theorem subtotal_eq (f : Nat → Nat) (n : Nat) :
    subtotal f n = ∑ j ∈ Finset.Ico 2 (n + 2), f j := by
  induction n with
  | zero => simp [subtotal]
  | succ n ih =>
    rw [subtotal, ih, Finset.sum_Ico_succ_top (by omega : 2 ≤ n + 2)]

set_option maxRecDepth 8000 in
theorem components :
    (∑ j ∈ Finset.Ico 2 412, more j) = 3921475498 ∧
    (∑ j ∈ Finset.Ico 2 412, grid j) = 65375802 ∧
    (∑ j ∈ Finset.Ico 2 412, hits j) = 2513537298 ∧
    (∑ j ∈ Finset.Ico 2 412, finish j) = 464180 := by
  rw [← subtotal_eq more 410, ← subtotal_eq grid 410,
    ← subtotal_eq hits 410, ← subtotal_eq finish 410]
  decide +kernel

theorem join_steps : steps 410 = 6500852778 := by
  have eq : steps 410 = ∑ j ∈ Finset.Ico 2 412, join j := by
    change (∑ j ∈ Finset.Ico 2 412, nodeSteps j) = _
    refine Finset.sum_congr rfl fun j hj => ?_
    have := (Finset.mem_Ico.mp hj).2
    exact if_neg (by omega : ¬ 412 ≤ j)
  obtain ⟨m, g, h, a⟩ := components
  rw [eq]
  simp only [join, Finset.sum_add_distrib, m, g, h, a]

theorem join_blocks : blocks 410 = 115020 := by
  have eq : blocks 822 = 5 * 412 + blocks 410 := blocks_tips 412
  have total : blocks 822 = 117080 := bnd_total
  omega

theorem tip_totals : steps 822 = 265740 + steps 410 ∧ blocks 822 = 2060 + blocks 410 := by
  have s := steps_tips 412
  have b := blocks_tips 412
  rw [show 412 + 410 = 822 from rfl, show 645 * 412 = 265740 from rfl] at s
  rw [show 412 + 410 = 822 from rfl, show 5 * 412 = 2060 from rfl] at b
  exact ⟨s, b⟩

theorem batch_totals : steps 822 = 6501118518 ∧ blocks 822 = 117080 := by
  rw [tip_totals.1, tip_totals.2, join_steps, join_blocks]
  exact ⟨rfl, rfl⟩

theorem root_steps : rootSteps = 412807016 := by decide

/-- The root search adds steps and no HASH blocks. -/
theorem totals : steps 822 + rootSteps = 6913925534 ∧ blocks 822 = 117080 ∧
    4 * (steps 822 + rootSteps) = 27655702136 := by
  rw [batch_totals.1, root_steps]
  exact ⟨rfl, batch_totals.2, rfl⟩

/-- Convert the batch and root allowances plus the first inequality of `Fair`
into the retry bounds of the keygen tie. -/
theorem charge {k b c : Nat} (hk : k ≤ steps 822 + rootSteps)
    (hb : b ≤ blocks 822) (hc : c ≤ 4 * k + 130 * b) :
    k ≤ 6913925534 ∧ b ≤ 117080 ∧ c ≤ 130 * b + 27655702136 := by
  rw [totals.1] at hk
  rw [totals.2.1] at hb
  omega

#print axioms components
#print axioms totals
#print axioms charge

end Alias29.U2752.Top.Mem.RetryCost
