import SignSaveTop

/-!
The record-pointer invariant of the HT3 heap (docs/reduction/HT3FirstPassWalk2752.md).

Frame `j` sits at `frame j = 0x92000 + 64j`. Its list runs from START (word 0) to END (word 1).

* `InList s j p` : `p` is a whole record of frame `j`'s current list.
* `Lists s` : every nonroot list starts 8-aligned at or above `0x80000`, and ends inside memory.
* `Records s` : the two pointers at offset 16 of each record of a join `2 ≤ j < 412` are records
  of the current lists of children `2j` and `2j+1`.
* `source_mem` : with `x17` and `x18` records of frames 2 and 3, every `SaveTop.source s k`,
  `2 ≤ k < 824`, is a record of frame `k`.
* `readable` : so all of them satisfy `SaveTop.Source`, the condition of `HT3.Root.Readable`.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

def frame (j : Nat) : Word := BitVec.ofNat 64 (0x92000 + 64*j)

def listStart (s : MachineState) (j : Nat) : Nat := (extractWord32 (s.getMem (frame j)) 0).toNat
def listEnd (s : MachineState) (j : Nat) : Nat := (extractWord32 (s.getMem (frame j)) 1).toNat

def InList (s : MachineState) (j : Nat) (p : Word) : Prop :=
  ∃ i, p.toNat = listStart s j + 32*i ∧ listStart s j + 32*i + 32 ≤ listEnd s j

def Lists (s : MachineState) : Prop :=
  ∀ j, 2 ≤ j → j < 824 →
    0x80000 ≤ listStart s j ∧ listStart s j % 8 = 0 ∧ listEnd s j ≤ MEMORY_BYTES

def Records (s : MachineState) : Prop :=
  ∀ j, 2 ≤ j → j < 412 → ∀ p, InList s j p → ∀ b, b < 2 →
    InList s (2*j+b) (Signer.SaveTop.ptr (s.getMem (p+16)) b)

theorem InList.source {s : MachineState} {j : Nat} {p : Word} (lists : Lists s) (lo : 2 ≤ j)
    (hi : j < 824) (h : InList s j p) : Signer.SaveTop.Source p := by
  obtain ⟨i, eq, room⟩ := h
  obtain ⟨a, b, c⟩ := lists j lo hi
  exact ⟨by omega, by omega, by omega⟩

theorem source_mem {s : MachineState} (records : Records s)
    (left : InList s 2 (s.getReg .x17)) (right : InList s 3 (s.getReg .x18)) :
    ∀ k, 2 ≤ k → k < 824 → InList s k (Signer.SaveTop.source s k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro lo hi
    rw [Signer.SaveTop.source]
    by_cases small : k < 4
    · rw [if_pos small]
      rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
      · exact left
      · exact right
    · rw [if_neg small]
      have parent := ih (k/2) (by omega) (by omega) (by omega)
      have e : 2*(k/2) + k%2 = k := by omega
      have r := records (k/2) (by omega) (by omega) _ parent (k%2) (by omega)
      rw [e] at r
      exact r

theorem readable {s : MachineState} (lists : Lists s) (records : Records s)
    (left : InList s 2 (s.getReg .x17)) (right : InList s 3 (s.getReg .x18)) :
    ∀ k, 2 ≤ k → k < 824 → Signer.SaveTop.Source (Signer.SaveTop.source s k) :=
  fun k lo hi => (source_mem records left right k lo hi).source lists lo hi

/-- Both invariants read memory only. -/
theorem Lists.congr {s t : MachineState} (mem : t.mem = s.mem) (h : Lists s) : Lists t := by
  have g (p : Word) : t.getMem p = s.getMem p := by simp only [MachineState.getMem, mem]
  intro j lo hi
  simp only [listStart, listEnd, g]
  exact h j lo hi

theorem Records.congr {s t : MachineState} (mem : t.mem = s.mem) (h : Records s) :
    Records t := by
  have g (p : Word) : t.getMem p = s.getMem p := by simp only [MachineState.getMem, mem]
  intro j lo hi p hp b hb
  simp only [InList, listStart, listEnd, g] at hp ⊢
  exact h j lo hi p hp b hb

#print axioms InList.source
#print axioms source_mem
#print axioms readable
#print axioms Lists.congr
#print axioms Records.congr

end Alias29.U2752.SignerLog.HT3Walk
