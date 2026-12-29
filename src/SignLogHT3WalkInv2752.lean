import SignLogHT3WalkAdvance2752

/-!
The control invariant and the measure of the HT3 first pass
(docs/reduction/HT3FirstPassWalk2752.md, "Lazy schedule and control invariant" and
"Accounting").

At STEP `x` a join `j` draws record `x/2` of `drawChild j x` against the first `owed x` records
of `otherChild j x`. A join is *demanding* (CUR = 0, the drawn child owes record `x/2`) or
*suspended* (CUR the saved cursor, index `pos` in the partner list).

* `JoinOk` : the count relations of one join, and the cursor range when suspended.
* `Inv` : the heap, the registers, the control point (`seek k` or `resume k`), the draw path from
  the root and the record pointers.
* `mu` : records left, draws left, 220 per STEP left, partners left in suspended scans, and the
  seek credit `seekCredit k = 18(9 - log2 k) + 50`. `beta` : records left (one HASH block each).
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

def drawChild (j x : Nat) : Nat := 2*j + x % 2
def otherChild (j x : Nat) : Nat := 2*j + 1 - x % 2
def owed (x : Nat) : Nat := x / 2 + x % 2

/-- `a` is a strict ancestor of `k`. -/
def Anc (a k : Nat) : Prop := ∃ i, 1 ≤ i ∧ a = k / 2^i ∧ 1 ≤ a

/-- Every ancestor of `k` draws toward `k`. -/
def OnPath (st : Nat → Nat) (k : Nat) : Prop :=
  ∀ i, 1 ≤ k / 2^(i+1) → k / 2^i = drawChild (k / 2^(i+1)) (st (k / 2^(i+1)))

inductive Point where
  | seek (k : Nat)
  | resume (k : Nat)

def Point.frame : Point → Nat
  | .seek k => k
  | .resume k => k

/-- Partner index of a suspended cursor. -/
def pos (r : MachineState) (j x : Nat) (y : Word) : Nat :=
  (y.toNat - listStart r (otherChild j x)) / 32

structure JoinOk (r : MachineState) (c st : Nat → Nat) (cur : Nat → Word) (j : Nat) : Prop where
  other : c (otherChild j (st j)) = owed (st j)
  drawn : cur j = 0 → c (drawChild j (st j)) = st j / 2
  suspended : cur j ≠ 0 → c (drawChild j (st j)) = st j / 2 + 1 ∧
    ∃ i, 1 ≤ i ∧ i ≤ owed (st j) ∧
      (cur j).toNat = listStart r (otherChild j (st j)) + 32 * i

/-- At `resume k` the parent of `k` has just received its drawn record. -/
structure Received (c st : Nat → Nat) (cur : Nat → Word) (k : Nat) : Prop where
  other : c (otherChild (k/2) (st (k/2))) = owed (st (k/2))
  child : k = drawChild (k/2) (st (k/2))
  count : c k = st (k/2) / 2 + 1
  fresh : cur (k/2) = 0

/-- The registers every event keeps. -/
def kept : List Reg := [.x2, .x3, .x5, .x6, .x10, .x11, .x12, .x27, .x28]

structure Inv (b : Word) (r : MachineState) (M : Nat → Nat) (p : Point) (s : MachineState)
    (c st : Nat → Nat) (cur : Nat → Word) : Prop where
  shape : Shape r M
  heap : Heap r s c st cur
  regs : ∀ i ∈ kept, s.getReg i = r.getReg i
  rootReg : r.getReg .x6 = frame 1
  ports : TopHash.Ports r
  mode : s.getReg .x7 = 0
  pc : s.pc = (match p with | .seek _ => b | .resume _ => TopSeek.loc b 18)
  ptr : s.getReg .x4 = frame p.frame
  range : 1 ≤ p.frame ∧ p.frame < 824 ∧ (∀ k, p = .resume k → 2 ≤ k)
  path : OnPath st p.frame
  above : ∀ a, Anc a p.frame → cur a = 0 ∧ (2 ≤ a → c a < cap a)
  fresh : cur 1 = 0
  joinOk : ∀ j, 1 ≤ j → j < 412 → (∀ k, p = .resume k → j ≠ k/2) → JoinOk r c st cur j
  received : ∀ k, p = .resume k → Received c st cur k
  records : Records s

def seekCredit (k : Nat) : Nat := 18 * (9 - Nat.log2 k) + 50

def credit : Point → Nat
  | .seek k => seekCredit k
  | .resume _ => 0

/-- Draws done: STEP plus one while the current draw is suspended. -/
def done (st : Nat → Nat) (cur : Nat → Word) (j : Nat) : Nat := st j + if cur j = 0 then 0 else 1

def joinCost (r : MachineState) (j x : Nat) (y : Word) : Nat :=
  stepLeft (stepCap j) (x + if y = 0 then 0 else 1) + 220 * (stepCap j - x) +
    if y = 0 then 0 else 4 * (owed x - pos r j x y)

def mu (r : MachineState) (p : Point) (c st : Nat → Nat) (cur : Nat → Word) : Nat :=
  (∑ j ∈ nodes, recLeft (cap j) (c j)) + (∑ j ∈ joins, joinCost r j (st j) (cur j)) + credit p

def beta (c : Nat → Nat) : Nat := ∑ j ∈ nodes, (cap j - c j)

/-- `sum_update` for a function of any value type. -/
theorem sum_update' {α : Type} (s : Finset Nat) (f : Nat → α → Nat) (c : Nat → α) {j : Nat}
    (hj : j ∈ s) (v : α) :
    (∑ i ∈ s, f i (Function.update c j v i)) + f j (c j) = (∑ i ∈ s, f i (c i)) + f j v := by
  rw [← Finset.add_sum_erase s _ hj, ← Finset.add_sum_erase s (fun i => f i (c i)) hj]
  have rest : ∑ i ∈ s.erase j, f i (Function.update c j v i) = ∑ i ∈ s.erase j, f i (c i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [Function.update_self, rest]
  omega

theorem seekCredit_le (k : Nat) : seekCredit k ≤ 212 := by unfold seekCredit; omega

/-- Descending one level spends 18 of the seek credit. -/
theorem seekCredit_child {k : Nat} (lo : 1 ≤ k) (hk : k < 412) (b : Nat) (hb : b < 2) :
    seekCredit (2*k + b) + 18 = seekCredit k := by
  unfold seekCredit
  have e : Nat.log2 (2*k + b) = Nat.log2 k + 1 := by
    rw [show 2*k + b = (k*2 + b) by ring]
    rw [Nat.log2_def (k*2+b), if_pos (by omega)]
    rw [show (k*2+b)/2 = k by omega]
  have small : Nat.log2 k < 9 := by
    rw [Nat.log2_lt (by omega)]; omega
  rw [e]; omega

#print axioms sum_update'
#print axioms seekCredit_child

end Alias29.U2752.SignerLog.HT3Walk
