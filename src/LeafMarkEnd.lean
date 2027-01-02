import LeafMarkCode

/-! The HT3 endpoint writer and dispatch to the next chain. -/

namespace Alias29.U2752.LeafMark
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

def ending (m : Mode) := endCode ++ [if m = .sign then 0xe20a14e3 else 0xe20a1ee3]

private theorem end_at (m : Mode) : CodeAt m.image m.endpoint (ending m) := by
  cases m with
  | keygen => exact CodeAt.sub (tail_at .keygen) 19 9 (by decide)
  | sign => exact CodeAt.sub (tail_at .sign) 19 9 (by decide)

abbrev endK.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x9) (.c 1#64))
  let e1 : E := (.bin .sltu e0 (.c 22#64))
  let e2 : E := (.bin .mul (.c 24#64) (.reg .x9))
  let e3 : E := (.bin .add e2 (.reg .x28))
  ⟨⟨{ RegFile.init with r9 := e0, r20 := e1 }, [(⟨(some e3), 16#64⟩, (.reg .x15)), (⟨(some e3), 8#64⟩, (.reg .x14)), (⟨(some e3), 0#64⟩, (.reg .x13))], [.valid ⟨(some e3), 16#64⟩ 8, .valid ⟨(some e3), 8#64⟩ 8, .valid ⟨(some e3), 0#64⟩ 8]⟩, (.ite .ne e1 (.c 0#64) (.c 0x1844#64) (.c 0x1a0c#64)), .branch, 9, 12⟩
theorem endK : (symRun {} (ending .keygen) 6632 9) = some endK.res := by rfl
abbrev endS.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x9) (.c 1#64))
  let e1 : E := (.bin .sltu e0 (.c 22#64))
  let e2 : E := (.bin .mul (.c 24#64) (.reg .x9))
  let e3 : E := (.bin .add e2 (.reg .x28))
  ⟨⟨{ RegFile.init with r9 := e0, r20 := e1 }, [(⟨(some e3), 16#64⟩, (.reg .x15)), (⟨(some e3), 8#64⟩, (.reg .x14)), (⟨(some e3), 0#64⟩, (.reg .x13))], [.valid ⟨(some e3), 16#64⟩ 8, .valid ⟨(some e3), 8#64⟩ 8, .valid ⟨(some e3), 0#64⟩ 8]⟩, (.ite .ne e1 (.c 0#64) (.c 0x5f24#64) (.c 0x6100#64)), .branch, 9, 12⟩
theorem endS : (symRun {} (ending .sign) 24796 9) = some endS.res := by rfl

def finishing : Mode → Result | .keygen => endK.res | .sign => endS.res

def endpointAddr (d : Nat) : Word := BitVec.ofNat 64 (0x6000 + 24*d)
variable {m : Mode} {s : MachineState} {d : Nat}

theorem endpoint_nat (hd : d < 22) : (endpointAddr d).toNat = 0x6000 + 24*d :=
  Nat.mod_eq_of_lt (by omega)

private theorem end_run (pc : s.pc = m.endpoint) (ok : (finishing m).obligs s) :
    Steps m.image s 9 12 ((finishing m).toState s) := by
  cases m with
  | keygen => exact symRun_sound endK (end_at .keygen) s pc ok
  | sign => exact symRun_sound endS (end_at .sign) s pc ok

theorem endpoint (pc : s.pc = m.endpoint) (digit : s.getReg .x9 = BitVec.ofNat 64 d)
    (hd : d < 22) (base : s.getReg .x28 = 0x6000) :
    ∃ t, Steps m.image s 9 12 t ∧ t.pc = (if d+1 < 22 then m.chain else m.tailPC) ∧
      t.getReg .x9 = BitVec.ofNat 64 (d+1) ∧ RegsPreserved [.x9,.x20] s t ∧
      t.getMem (endpointAddr d) = s.getReg .x13 ∧
      t.getMem (endpointAddr d + 8) = s.getReg .x14 ∧
      t.getMem (endpointAddr d + 16) = s.getReg .x15 ∧
      ∀ a, a ≠ endpointAddr d → a ≠ endpointAddr d + 8 → a ≠ endpointAddr d + 16 →
        t.getMem a = s.getMem a := by
  let t := (finishing m).toState s
  let dest := 24#64 * s.getReg .x9 + s.getReg .x28
  have addr : dest = endpointAddr d := by
    apply BitVec.eq_of_toNat_eq
    simp [dest, digit, base, BitVec.toNat_add, BitVec.toNat_mul, endpoint_nat hd]
    omega
  have ok : (finishing m).obligs s := by
    have valid : accessValid (dest + 16) 8 = true ∧ accessValid (dest + 8) 8 = true ∧
        accessValid (dest + 0) 8 = true := by
      rw [addr]
      refine ⟨?_,?_,?_⟩ <;> apply accessValid_of_nat <;>
        simp [BitVec.toNat_add, endpoint_nat hd, MEMORY_BYTES,
          Nat.mod_eq_of_lt (show 24576 + 24*d + 16 < 18446744073709551616 by omega),
          Nat.mod_eq_of_lt (show 24576 + 24*d + 8 < 18446744073709551616 by omega)] <;> omega
    cases m <;> exact valid
  have incr : s.getReg .x9 + 1 = BitVec.ofNat 64 (d+1) := by
    rw [digit, BitVec.ofNat_add]
    rfl
  have mem (a : Word) : t.getMem a =
      if a = dest + 16 then s.getReg .x15 else
      if a = dest + 8 then s.getReg .x14 else
      if a = dest + 0 then s.getReg .x13 else s.getMem a := by cases m <;> rfl
  simp only [addr, add_zero] at mem
  refine ⟨t, end_run pc ok, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have branch : t.pc =
        if ((if (s.getReg .x9 + 1).ult 22 then 1#64 else 0#64) != 0)
        then m.chain else m.tailPC := by cases m <;> rfl
    rw [branch, incr]
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (show d+1 < 2^64 by omega), show (22 : Word).toNat = 22 from rfl]
    by_cases h : d+1 < 22 <;> simp [h]
  · cases m <;> exact incr
  · exact SymState.regsPreserved (st := (finishing m).st) (by cases m <;> decide) s _
  · rw [mem, if_neg (by simp), if_neg (by simp), if_pos rfl]
  · rw [mem, if_neg (by simp), if_pos rfl]
  · rw [mem, if_pos rfl]
  · intro a n0 n8 n16
    rw [mem, if_neg n16, if_neg n8, if_neg n0]

#print axioms endpoint
end Alias29.U2752.LeafMark
