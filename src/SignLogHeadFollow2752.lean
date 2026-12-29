import SignLogHeadCompare2752

/-! See docs/reduction/SignLogHeadAppend2752.md. -/
namespace Alias29.U2752.LogHeads.Append
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

variable {im : Image} {s t u : MachineState} {p q endSlot : Word} {xs : List Word} {r : Nat}

open scoped Classical

theorem debit (site : Site im) (pc : s.pc = 0x3c8c)
    (count : s.getReg .x17 = BitVec.ofNat 64 (r+1)) (small : r < 256) :
    ∃ t, Steps im s 2 2 t ∧ Same s t ∧ t.getReg .x16 = s.getReg .x16 ∧
      t.getReg .x17 = BitVec.ofNat 64 r ∧ t.pc = if r = 0 then 0x3ca8 else 0x3c94 := by
  let a := (s.setReg .x17 (BitVec.ofNat 64 r)).setPC 0x3c90
  have sub : Steps im s 1 1 a := by
    refine one (m := .alu .x17 .add (.reg .x17) (.imm 18446744073709551615))
      (CodeAt.fetch_at site 5 _ rfl s pc) rfl rfl ?_
    change some ((s.setReg .x17 (s.getReg .x17 + 18446744073709551615)).setPC (s.pc + 4)) = _
    rw [count,BitVec.ofNat_add,BitVec.add_assoc,
      show BitVec.ofNat 64 1 + 18446744073709551615 = 0#64 from rfl,BitVec.add_zero,pc]
    rfl
  let b := a.setPC (if r = 0 then 0x3ca8 else 0x3c94)
  have branch : Steps im a 1 1 b := by
    refine one (m := .branch .eq .x17 .x0 24) (CodeAt.fetch_at site 6 _ rfl a rfl) rfl rfl ?_
    have eq : BitVec.ofNat 64 r = 0 ↔ r = 0 := by
      rw [BitVec.toNat_eq,bv_ofNat_toNat_of_lt (by omega),show (0:Word).toNat = 0 from rfl]
    change some (a.setPC (if BitVec.ofNat 64 r == 0 then 0x3ca8 else 0x3c94)) = _
    simp only [beq_iff_eq,eq] <;> rfl
  refine ⟨b,sub.trans branch,⟨?_,rfl⟩,rfl,rfl,rfl⟩
  intro x hx
  cases x <;> first | rfl | exact absurd hx (by unfold clobber; decide)

theorem follow (site : Site im) (pc : s.pc = 0x3c94)
    (atNode : s.getReg .x16 = p) (node : Node p) (count : s.getReg .x17 = BitVec.ofNat 64 r) :
    ∃ t, Steps im s 3 3 t ∧ Same s t ∧ Cursor t (p+28) r := by
  let a := (s.setReg .x18 (p+28)).setPC 0x3c98
  have link : Steps im s 1 1 a := by
    refine one (m := .alu .x18 .add (.reg .x16) (.imm 28))
      (CodeAt.fetch_at site 7 _ rfl s pc) rfl rfl ?_
    change some ((s.setReg .x18 (s.getReg .x16 + 28)).setPC (s.pc + 4)) = _
    rw [atNode,pc]
    rfl
  let b := (a.setReg .x16 (pointer s (p+28))).setPC 0x3c9c
  have load : Steps im a 1 1 b := by
    refine one (m := .load .wu .x16 .x16 28) (CodeAt.fetch_at site 8 _ rfl a rfl) rfl rfl ?_
    rw [Micro.exec,show a.getReg .x16 = p from atNode,LoadKind.width,if_pos node.link]
    rfl
  have jump : Steps im b 1 1 (b.setPC 0x3c78) := by
    have j : Steps im b 1 1 (b.setPC (b.pc + (0xffffffffffffffdc:Word))) :=
      one (m := .jal .x0 (0xffffffffffffffdc:Word)) (CodeAt.fetch_at site 9 _ rfl b rfl) rfl rfl rfl
    rwa [show b.pc + (0xffffffffffffffdc:Word) = 0x3c78 by
      rw [show b.pc = 0x3c9c from rfl]; decide] at j
  refine ⟨_,(link.trans load).trans jump,⟨?_,rfl⟩,rfl,rfl,rfl,count⟩
  intro x hx
  cases x <;> first | rfl | exact absurd hx (by unfold clobber; decide)

end Alias29.U2752.LogHeads.Append
