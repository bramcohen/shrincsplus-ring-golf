import HypertreeLeafSteps

/-! The reference fragment at every input, with boundary cases at the
last deep and first shallow leaves. -/

namespace Alias29.U2752.LeafAnswer.Example
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

def image : Image := ⟨code, []⟩

def start (p : Site) (a : Answer) : MachineState where
  pc := 0x1000
  regs
    | .x8 => BitVec.ofNat 64 p.layer.val
    | .x9 => BitVec.ofNat 64 p.leaf.val
    | .x12 => 4112
    | .x15 => p.sibling.extractLsb' 0 64
    | .x16 => p.sibling.extractLsb' 64 64
    | .x17 => BitVec.ofNat 64 (high p.sibling)
    | .x18 => BitVec.ofNat 64 p.header.toNat
    | .x19 => p.tree
    | _ => 0
  mem w :=
    if w = 4112 then a.extractLsb' 0 64
    else if w = 4120 then a.extractLsb' 64 64
    else if w = 4128 then a.extractLsb' 128 64
    else if w = 4136 then a.extractLsb' 192 64
    else 0

theorem test (p : Site) (a : Answer) :
    ∃ t, Steps image (start p a) (19 + extra p) (22 + extra p) t ∧ Output (start p a) t p a :=
  run (CodeAt.self code (by decide))
    ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

def edge (i : Fin 4) (k : Fin 4096) : Site :=
  ⟨i, k, 0x0123456789, 0x123456789abcdef0, BitVec.allOnes 129⟩

/-- Low 128 bits all ones. The next limb is 261, reducing to 130.
The last word does not affect the node. -/
def answer : Answer := 0xabba#64 ++ 261#64 ++ BitVec.allOnes 128

theorem boundaries :
    index 1 959 = 959 ∧ index 1 960 = 480 ∧
    index 3 311 = 311 ∧ index 3 312 = 156 ∧
    extra (edge 1 959) = 8 ∧ extra (edge 1 960) = 0 ∧
    extra (edge 3 311) = 8 ∧ extra (edge 3 312) = 0 ∧
    (node 1 answer).toNat + 1 = 131 * 2^119 ∧
    (node 3 answer).toNat + 1 = 131 * 2^120 := by decide +kernel

theorem swapped : ∃ t, Steps image (start (edge 1 959) answer) 27 30 t ∧
    t.getReg .x14 = 1 ∧ t.getReg .x17 = 0 ∧
    t.getReg .x16 = (node 1 answer).extractLsb' 64 64 := by
  obtain ⟨t, st, out⟩ := test (edge 1 959) answer
  have odd : ¬ (edge 1 959).even := by decide
  have l := out.left
  have r := out.right
  rw [Site.left, if_neg odd] at l
  rw [Site.right, if_neg odd] at r
  rw [extra, if_neg odd] at st
  exact ⟨t, st, by rw [l.2.2]; decide +kernel, by rw [r.2.2, high_zero]; rfl, r.2.1⟩

theorem kept : ∃ t, Steps image (start (edge 3 312) answer) 19 22 t ∧
    t.getReg .x14 = 0 ∧ t.getReg .x17 = 1 ∧
    t.getReg .x13 = (node 3 answer).extractLsb' 64 64 := by
  obtain ⟨t, st, out⟩ := test (edge 3 312) answer
  have even : (edge 3 312).even := by decide
  have l := out.left
  have r := out.right
  rw [Site.left, if_pos even] at l
  rw [Site.right, if_pos even] at r
  rw [extra, if_pos even] at st
  exact ⟨t, st, by rw [l.2.2, high_zero]; rfl, by rw [r.2.2]; decide +kernel, l.2.1⟩

#print axioms test
#print axioms boundaries
#print axioms swapped
#print axioms kept
end Alias29.U2752.LeafAnswer.Example
