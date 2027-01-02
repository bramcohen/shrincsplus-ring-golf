import SignLogHT3WalkRun2752

/-!
The join facts the second pass needs from the first-pass exit
(docs/reduction/SignLogHT3WalkReturnPlan2752.md, "Join phase design").

* `CurOk r c st cur j` : a saved cursor of join `j` sits at partner `i` with `1 ≤ i ≤ owed`,
  `i ≤` the partner's count, and STEP below `stepCap`.
* `JoinsOk r c st cur` : every join `2 ≤ j < 412` has STEP ≤ `stepCap` and `CurOk`.
* `Inv.joinsOk` : the first-pass invariant gives it at a seek point and at a resume below the root.
* `JoinsOk.root` (changing the root's cursor) and `JoinsOk.mono` (counts that only grow) keep it.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

/-- The saved-cursor facts of a join. -/
def CurOk (r : MachineState) (c st : Nat → Nat) (cur : Nat → Word) (j : Nat) : Prop :=
  cur j ≠ 0 → st j < stepCap j ∧ ∃ i, 1 ≤ i ∧ i ≤ owed (st j) ∧ i ≤ c (otherChild j (st j)) ∧
    (cur j).toNat = listStart r (otherChild j (st j)) + 32 * i

/-- STEP plus the suspended draw stays within the children's caps. -/
def LowOk (st : Nat → Nat) (cur : Nat → Word) (j : Nat) : Prop :=
  st j + (if cur j = 0 then 0 else 1) ≤ 2 * cap (2 * j)

def JoinsOk (r : MachineState) (c st : Nat → Nat) (cur : Nat → Word) : Prop :=
  ∀ j, 2 ≤ j → j < 412 → st j ≤ stepCap j ∧ CurOk r c st cur j ∧ LowOk st cur j

variable {b : Word} {r s : MachineState} {M : Nat → Nat} {p : Point}
variable {c st c' : Nat → Nat} {cur : Nat → Word}

theorem Inv.joinsOk (inv : Inv b r M p s c st cur) (hp : ∀ k, p = .resume k → k / 2 = 1) :
    JoinsOk r c st cur := by
  intro j lo hj
  have ok := inv.joinOk j (by omega) hj (fun k e => by have := hp k e; omega)
  have o2 : 2 ≤ otherChild j (st j) := by unfold otherChild; omega
  have o3 : otherChild j (st j) < 824 := by unfold otherChild; omega
  have bd := inv.heap.bound _ o2 o3
  have lt := step_lt_cap (x := st j) hj (by rw [← ok.other]; exact bd)
  have d2 : 2 ≤ drawChild j (st j) := by unfold drawChild; omega
  have d3 : drawChild j (st j) < 824 := by unfold drawChild; omega
  have bdd := inv.heap.bound _ d2 d3
  have sib := cap_sibling hj
  have eo : cap (otherChild j (st j)) = cap (2*j) := by
    unfold otherChild
    rcases Nat.mod_two_eq_zero_or_one (st j) with h2 | h2 <;> rw [h2]
    · exact sib
    · simp
  have ed : cap (drawChild j (st j)) = cap (2*j) := by
    unfold drawChild
    rcases Nat.mod_two_eq_zero_or_one (st j) with h2 | h2 <;> rw [h2]
    · simp
    · exact sib
  rw [eo] at bd; rw [ed] at bdd
  have oth := ok.other
  refine ⟨by omega, fun hy => ⟨lt, ?_⟩, ?_⟩
  · obtain ⟨_, i, i1, i2, e⟩ := ok.suspended hy
    exact ⟨i, i1, i2, by rw [ok.other]; exact i2, e⟩
  · unfold LowOk
    by_cases hy : cur j = 0
    · rw [if_pos hy]; unfold owed at oth; omega
    · rw [if_neg hy]
      have dr := (ok.suspended hy).1
      unfold owed at oth; omega

theorem JoinsOk.root (h : JoinsOk r c st cur) (y : Word) :
    JoinsOk r c st (Function.update cur 1 y) := by
  intro j lo hj
  obtain ⟨a, b', l⟩ := h j lo hj
  refine ⟨a, fun hy => ?_, ?_⟩
  · rw [Function.update_of_ne (by omega)] at hy ⊢
    exact b' hy
  · unfold LowOk at l ⊢; rw [Function.update_of_ne (by omega)]; exact l

theorem JoinsOk.mono (h : JoinsOk r c st cur) (le : ∀ j, c j ≤ c' j) : JoinsOk r c' st cur := by
  intro j lo hj
  obtain ⟨a, b', l⟩ := h j lo hj
  refine ⟨a, fun hy => ?_, l⟩
  obtain ⟨lt, i, i1, i2, i3, e⟩ := b' hy
  exact ⟨lt, i, i1, i2, i3.trans (le _), e⟩

#print axioms Inv.joinsOk

end Alias29.U2752.SignerLog.HT3Walk
