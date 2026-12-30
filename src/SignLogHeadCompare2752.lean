import SignLogHeadChain2752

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

theorem compare (site : Site im) (pc : s.pc = 0x3c78) (atNode : s.getReg .x16 = p)
    (node : Node p) :
    ∃ t k, Steps im s k k t ∧ k ≤ 5 ∧ Same s t ∧
      t.getReg .x16 = p ∧ t.getReg .x17 = s.getReg .x17 ∧
      t.pc = if Different s p then 0x3c8c else 0x3ca8 := by
  let a := s.setPC 0x3c7c
  have test : Steps im s 1 1 a := by
    refine one (m := .branch .eq .x16 .x0 40) (CodeAt.fetch_at site 0 _ rfl s pc) rfl rfl ?_
    simp only [Micro.exec,CmpOp.eval,atNode,show s.getReg .x0 = 0 from rfl,
      beq_iff_eq,if_neg node.nonzero,pc]
    rfl
  let b := (a.setReg .x19 (s.getMem p)).setPC 0x3c80
  have lo : Steps im a 1 1 b := by
    refine one (m := .load .d .x19 .x16 0#64) (CodeAt.fetch_at site 1 _ rfl a rfl) rfl rfl ?_
    rw [Micro.exec,BitVec.add_zero,show a.getReg .x16 = p from atNode,
      LoadKind.width,if_pos node.low]
    rfl
  let c := b.setPC (if s.getMem p = s.getReg .x13 then 0x3c84 else 0x3c8c)
  have check : Steps im b 1 1 c := by
    refine one (m := .branch .ne .x19 .x13 12) (CodeAt.fetch_at site 2 _ rfl b rfl) rfl rfl ?_
    change some (b.setPC (if s.getMem p != s.getReg .x13 then 0x3c8c else 0x3c84)) = _
    simp only [bne_iff_ne,ne_eq,ite_not] <;> rfl
  have front := (test.trans lo).trans check
  by_cases low : s.getMem p = s.getReg .x13
  · have here : c.pc = 0x3c84 := by unfold c; exact if_pos low
    let d := (c.setReg .x19 (s.getMem (p+8))).setPC 0x3c88
    have hi : Steps im c 1 1 d := by
      refine one (m := .load .d .x19 .x16 8) (CodeAt.fetch_at site 3 _ rfl c here) rfl rfl ?_
      rw [Micro.exec,show c.getReg .x16 = p from atNode,LoadKind.width,if_pos node.high,here]
      rfl
    let e := d.setPC (if s.getMem (p+8) = s.getReg .x15 then 0x3ca8 else 0x3c8c)
    have last : Steps im d 1 1 e := by
      refine one (m := .branch .eq .x19 .x15 32) (CodeAt.fetch_at site 4 _ rfl d rfl) rfl rfl ?_
      change some (d.setPC (if s.getMem (p+8) == s.getReg .x15 then 0x3ca8 else 0x3c8c)) = _
      simp only [beq_iff_eq] <;> rfl
    refine ⟨e,5,(front.trans hi).trans last,by decide,⟨?_,rfl⟩,atNode,rfl,?_⟩
    · intro r hr
      cases r <;> first | rfl | exact absurd hr (by unfold clobber; decide)
    · change (if s.getMem (p+8) = s.getReg .x15 then (0x3ca8:Word) else 0x3c8c) = _
      unfold Different
      split_ifs <;> first | rfl | tauto
  · have diff : Different s p := Or.inl low
    refine ⟨c,3,front,by decide,⟨?_,rfl⟩,atNode,rfl,?_⟩
    · intro r hr
      cases r <;> first | rfl | exact absurd hr (by unfold clobber; decide)
    · rw [if_pos diff]
      exact if_neg low

theorem miss (site : Site im) (pc : s.pc = 0x3ca8) :
    Steps im s 1 1 (s.setPC ((s.getReg .x1 + 624) &&& ~~~1#64)) := by
  exact one (m := .jalr .x0 .x1 624) (CodeAt.fetch_at site 12 _ rfl s pc) rfl rfl rfl

theorem insert (site : Site im) (pc : s.pc = 0x3c78) (zero : s.getReg .x16 = 0)
    (arg : s.getReg .x18 = q) (valid : accessValid q 4 = true) :
    Steps im s 3 3 ((s.setWord32 q ((s.getReg .x8).truncate 32)).setPC
      ((s.getReg .x1 + 44) &&& ~~~1#64)) := by
  let a := s.setPC 0x3ca0
  have test : Steps im s 1 1 a := by
    refine one (m := .branch .eq .x16 .x0 40) (CodeAt.fetch_at site 0 _ rfl s pc) rfl rfl ?_
    rw [Micro.exec,zero,pc]
    rfl
  let b := (a.setWord32 q ((s.getReg .x8).truncate 32)).setPC 0x3ca4
  have store : Steps im a 1 1 b := by
    refine one (m := .store .w .x18 .x8 0#64) (CodeAt.fetch_at site 10 _ rfl a rfl) rfl rfl ?_
    rw [Micro.exec,BitVec.add_zero,show a.getReg .x18 = q from arg,
      StoreKind.width,if_pos valid]
    rfl
  have ret : Steps im b 1 1 (b.setPC ((b.getReg .x1 + 44) &&& ~~~1#64)) :=
    one (m := .jalr .x0 .x1 44) (CodeAt.fetch_at site 11 _ rfl b rfl) rfl rfl rfl
  exact (test.trans store).trans ret

end Alias29.U2752.LogHeads.Append
