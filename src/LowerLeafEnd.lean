import LowerLeafStore

/-! Endpoint writes and dispatch to either the next Horner loop or
the output copy for the three final nodes. -/

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LeafMark (endpointAddr endpoint_nat)
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000

def ending (l : Layer) : List (BitVec 32) := LeafMark.endCode.take 7 ++
  if layer l = 1 then [0x0164ba13,0xe20a18e3] else [0x0154ba13,0xe40a12e3]

theorem end_at (l : Layer) : CodeAt Signer.image (endpointPC l) (ending l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev end0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x9) (.c 1#64))
  let e1 : E := (.bin .sltu e0 (.c 21#64))
  let e2 : E := (.bin .mul (.c 24#64) (.reg .x9))
  let e3 : E := (.bin .add e2 (.reg .x28))
  ⟨⟨{ RegFile.init with r9 := e0, r20 := e1 }, [(⟨(some e3), 16#64⟩, (.reg .x15)), (⟨(some e3), 8#64⟩, (.reg .x14)), (⟨(some e3), 0#64⟩, (.reg .x13))], [.valid ⟨(some e3), 16#64⟩ 8, .valid ⟨(some e3), 8#64⟩ 8, .valid ⟨(some e3), 0#64⟩ 8]⟩, (.ite .ne e1 (.c 0#64) (.c 0x3f10#64) (.c 0x40d0#64)), .branch, 9, 12⟩
theorem end0 : (symRun {} (ending .ht0) 0x40ac 9) = some end0.res := by rfl
abbrev end1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x9) (.c 1#64))
  let e1 : E := (.bin .sltu e0 (.c 22#64))
  let e2 : E := (.bin .mul (.c 24#64) (.reg .x9))
  let e3 : E := (.bin .add e2 (.reg .x28))
  ⟨⟨{ RegFile.init with r9 := e0, r20 := e1 }, [(⟨(some e3), 16#64⟩, (.reg .x15)), (⟨(some e3), 8#64⟩, (.reg .x14)), (⟨(some e3), 0#64⟩, (.reg .x13))], [.valid ⟨(some e3), 16#64⟩ 8, .valid ⟨(some e3), 8#64⟩ 8, .valid ⟨(some e3), 0#64⟩ 8]⟩, (.ite .ne e1 (.c 0#64) (.c 0x4a28#64) (.c 0x4bfc#64)), .branch, 9, 12⟩
theorem end1 : (symRun {} (ending .ht1) 0x4bd8 9) = some end1.res := by rfl
abbrev end2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x9) (.c 1#64))
  let e1 : E := (.bin .sltu e0 (.c 21#64))
  let e2 : E := (.bin .mul (.c 24#64) (.reg .x9))
  let e3 : E := (.bin .add e2 (.reg .x28))
  ⟨⟨{ RegFile.init with r9 := e0, r20 := e1 }, [(⟨(some e3), 16#64⟩, (.reg .x15)), (⟨(some e3), 8#64⟩, (.reg .x14)), (⟨(some e3), 0#64⟩, (.reg .x13))], [.valid ⟨(some e3), 16#64⟩ 8, .valid ⟨(some e3), 8#64⟩ 8, .valid ⟨(some e3), 0#64⟩ 8]⟩, (.ite .ne e1 (.c 0#64) (.c 0x552c#64) (.c 0x56ec#64)), .branch, 9, 12⟩
theorem end2 : (symRun {} (ending .ht2) 0x56c8 9) = some end2.res := by rfl

def finishing : Layer → Result | .ht0 => end0.res | .ht1 => end1.res | .ht2 => end2.res

variable {l : Layer} {s t : MachineState} {d : Nat}

structure Endpoint (l : Layer) (s t : MachineState) (d : Nat) : Prop where
  pc : t.pc = if d+1 < chains l then chainPC l else tailPC l
  digit : t.getReg .x9 = BitVec.ofNat 64 (d+1)
  regs : RegsPreserved [.x9,.x20] s t
  lo : t.getMem (endpointAddr d) = s.getReg .x13
  mid : t.getMem (endpointAddr d + 8) = s.getReg .x14
  hi : t.getMem (endpointAddr d + 16) = s.getReg .x15
  frame : ∀ a, a ≠ endpointAddr d → a ≠ endpointAddr d + 8 → a ≠ endpointAddr d + 16 →
    t.getMem a = s.getMem a

theorem max_chains (l : Layer) : chains l ≤ 22 := by cases l <;> decide

theorem endpoint (pc : s.pc = endpointPC l) (digit : s.getReg .x9 = BitVec.ofNat 64 d)
    (hd : d < chains l) (ends : s.getReg .x28 = 0x6000) :
    ∃ t, Steps Signer.image s 9 12 t ∧ Endpoint l s t d := by
  let t := (finishing l).toState s
  let dest := 24#64 * s.getReg .x9 + s.getReg .x28
  have small := lt_of_lt_of_le hd (max_chains l)
  have addr : dest = endpointAddr d := by
    apply BitVec.eq_of_toNat_eq
    simp [dest,digit,ends,BitVec.toNat_add,BitVec.toNat_mul,endpoint_nat small]
    omega
  have ok : (finishing l).obligs s := by
    have valid : accessValid (dest + 16) 8 = true ∧ accessValid (dest + 8) 8 = true ∧
        accessValid (dest + 0) 8 = true := by
      rw [addr]
      refine ⟨?_,?_,?_⟩ <;> apply accessValid_of_nat <;>
        simp [BitVec.toNat_add,endpoint_nat small,MEMORY_BYTES,
          Nat.mod_eq_of_lt (show 24576 + 24*d + 16 < 18446744073709551616 by omega),
          Nat.mod_eq_of_lt (show 24576 + 24*d + 8 < 18446744073709551616 by omega)] <;> omega
    cases l <;> exact valid
  have run : Steps Signer.image s 9 12 t := by
    cases l with
    | ht0 => exact symRun_sound end0 (end_at .ht0) s pc ok
    | ht1 => exact symRun_sound end1 (end_at .ht1) s pc ok
    | ht2 => exact symRun_sound end2 (end_at .ht2) s pc ok
  have incr : s.getReg .x9 + 1 = BitVec.ofNat 64 (d+1) := by
    rw [digit,BitVec.ofNat_add]
    rfl
  have mem (a : Word) : t.getMem a =
      if a = dest + 16 then s.getReg .x15 else
      if a = dest + 8 then s.getReg .x14 else
      if a = dest + 0 then s.getReg .x13 else s.getMem a := by cases l <;> rfl
  simp only [addr,add_zero] at mem
  refine ⟨t,run,?_,?_,SymState.regsPreserved (st := (finishing l).st)
    (by cases l <;> decide) s _,?_,?_,?_,?_⟩
  · have branch : t.pc =
        if ((if (s.getReg .x9 + 1).ult (BitVec.ofNat 64 (chains l)) then 1#64 else 0#64) != 0)
        then chainPC l else tailPC l := by cases l <;> rfl
    rw [branch,incr]
    have := max_chains l
    simp only [BitVec.ult,decide_eq_true_eq,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show d+1 < 2^64 by omega),Nat.mod_eq_of_lt (show chains l < 2^64 by omega)]
    by_cases h : d+1 < chains l <;> simp [h]
  · cases l <;> exact incr
  · rw [mem,if_neg (by simp),if_neg (by simp),if_pos rfl]
  · rw [mem,if_neg (by simp),if_pos rfl]
  · rw [mem,if_pos rfl]
  · intro a n0 n8 n16
    rw [mem,if_neg n16,if_neg n8,if_neg n0]

#print axioms endpoint

end Alias29.U2752.LowerLeaf
