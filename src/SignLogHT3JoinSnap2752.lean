import SignLogHT3JoinRead2752
import SignLogHT3JoinMatch2752
import SignLogHT3JoinDispatch2752

/-!
The join-phase invariant (docs/reduction/SignLogHT3WalkReturnPlan2752.md, "Join phase design").

* `JAt b r M pcv f c st cur q s` : at `pcv` (the seek `b`, or `loc 159` at full) in mode one with
  x4 = frame `f`. `HeapUpTo f` holds against the snapshot `q`, along with the 72C footprint, `JMem`,
  the ports, the kept registers (`jkept`) and the link. Each join `≤ f` has STEP ≤ `stepCap`, and a saved
  cursor at partner `i` with `1 ≤ i ≤ owed`, `i ≤` the partner's count and STEP < `stepCap`.
* `JAt.move` : one lazy event at `f` keeps `JAt`, given the new heap and the register facts.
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

/-- The registers the join phase keeps: `kept` without x28, which the combine uses. -/
def jkept : List Reg := [.x2, .x3, .x5, .x6, .x10, .x11, .x12, .x27]

theorem jkept_kept : ∀ i ∈ jkept, i ∈ kept := by decide

structure JAt (b : Word) (r : MachineState) (M : Nat → Nat) (pcv : Word) (f : Nat)
    (c st : Nat → Nat) (cur : Nat → Word) (q s : MachineState) : Prop where
  pc : s.pc = pcv
  mode : s.getReg .x7 = 1
  ptr : s.getReg .x4 = frame f
  lo : 2 ≤ f
  hi : f < 412
  heap : HeapUpTo f q s c st cur
  shape : Shape q M
  apart : ∀ j k, 2 ≤ j → j < k → k < 824 → listStart q j + 72 * cap j ≤ listStart q k
  top : ∀ j, 2 ≤ j → j < 824 → listStart q j + 72 * cap j ≤ 2^24
  above : ∀ j, 2 ≤ j → j < 824 → 0xc0000 ≤ listStart q j
  mem : JMem q s f c
  regs : ∀ i ∈ jkept, s.getReg i = r.getReg i
  rootReg : r.getReg .x6 = frame 1
  ports : TopHash.Ports r
  start : ∀ j, 1 ≤ j → j < 824 → listStart q j = listStart r j
  free : ¬ Written q 0xb2000
  link : q.getMem 0xb2000 = r.getMem 0xb2000
  stepOk : ∀ j, 1 ≤ j → j ≤ f → st j ≤ stepCap j
  curOk : ∀ j, 1 ≤ j → j ≤ f → CurOk r c st cur j

variable {b : Word} {r q s t : MachineState} {M : Nat → Nat} {pcv pcv' : Word} {f : Nat}
variable {c st c' st' : Nat → Nat} {cur cur' : Nat → Word}

theorem JAt.portsS (h : JAt b r M pcv f c st cur q s) : TopHash.Ports s := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.ports
  exact ⟨(h.regs .x5 (by simp [jkept])).trans a1, (h.regs .x10 (by simp [jkept])).trans a2,
    (h.regs .x11 (by simp [jkept])).trans a3, (h.regs .x12 (by simp [jkept])).trans a4,
    (h.regs .x27 (by simp [jkept])).trans a5⟩

theorem JAt.x6 (h : JAt b r M pcv f c st cur q s) : s.getReg .x6 = frame 1 :=
  (h.regs .x6 (by simp [jkept])).trans h.rootReg

theorem JAt.move (h : JAt b r M pcv f c st cur q s) (pc : t.pc = pcv')
    (heap : HeapUpTo f q t c' st' cur') (keep : LazyKeep q s t f)
    (regs : ∀ i, i ∈ jkept → t.getReg i = s.getReg i) (x7 : t.getReg .x7 = s.getReg .x7)
    (ptr : t.getReg .x4 = frame f) (same : ∀ j, f < j → c' j = c j)
    (stepOk : ∀ j, 1 ≤ j → j ≤ f → st' j ≤ stepCap j)
    (curOk : ∀ j, 1 ≤ j → j ≤ f → CurOk r c' st' cur' j) :
    JAt b r M pcv' f c' st' cur' q t :=
  ⟨pc, x7.trans h.mode, ptr, h.lo, h.hi, heap, h.shape, h.apart, h.top, h.above,
    h.mem.move keep h.shape h.apart h.top h.lo (by have := h.hi; omega) same,
    fun i hi => (regs i hi).trans (h.regs i hi), h.rootReg, h.ports, h.start, h.free, h.link,
    stepOk, curOk⟩

/-- `CurOk` after a change at `f` only. -/
theorem curOk_other {j : Nat} (h : CurOk r c st cur j) (hj : j < f)
    (sc : ∀ k, f ≤ k → c k ≤ c' k) (eq : ∀ k, k < f → c' k = c k)
    (ss : st' j = st j) (cc : cur' j = cur j) : CurOk r c' st' cur' j := by
  intro hy
  rw [cc] at hy
  obtain ⟨lt, i, i1, i2, i3, e⟩ := h hy
  refine ⟨by rw [ss]; exact lt, i, i1, by rw [ss]; exact i2, ?_, by rw [cc, ss]; exact e⟩
  rw [ss]
  by_cases o : otherChild j (st j) < f
  · rw [eq _ o]; exact i3
  · exact i3.trans (sc _ (by omega))

#print axioms JAt.move
#print axioms curOk_other

end Alias29.U2752.SignerLog.HT3Walk
