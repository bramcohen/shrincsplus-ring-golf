import LeafMarkCode

/-! After the last endpoint, copy the last three 24-byte records and
choose between the next leaf, the next group and the final return. -/

namespace Alias29.U2752.LeafMark
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1800000

def triples (f : Nat) : Word := BitVec.ofNat 64 (0x80000 + 72*f)

variable {m : Mode} {s : MachineState} {f : Nat}

theorem copy_at (m : Mode) : CodeAt m.image m.tailPC copyCode := by
  cases m with
  | keygen => exact CodeAt.sub (tail_at .keygen) 28 21 (by decide)
  | sign => exact CodeAt.sub (tail_at .sign) 28 21 (by decide)

abbrev copy.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x28) (.c 0x208#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r3 := (.bin .add (.reg .x3) (.c 72#64)), r4 := (.bin .add (.reg .x4) (.c 1#64)), r20 := e1, r27 := (.bin .add (.reg .x27) (.c 1#64)) }, [(⟨(some (.reg .x3)), 64#64⟩, e1), (⟨(some (.reg .x3)), 56#64⟩, (.ld (.bin .add (.reg .x28) (.c 0x200#64)))), (⟨(some (.reg .x3)), 48#64⟩, (.ld (.bin .add (.reg .x28) (.c 0x1f8#64)))), (⟨(some (.reg .x3)), 40#64⟩, (.ld (.bin .add (.reg .x28) (.c 0x1f0#64)))), (⟨(some (.reg .x3)), 32#64⟩, (.ld (.bin .add (.reg .x28) (.c 0x1e8#64)))), (⟨(some (.reg .x3)), 24#64⟩, (.ld (.bin .add (.reg .x28) (.c 0x1e0#64)))), (⟨(some (.reg .x3)), 16#64⟩, (.ld (.bin .add (.reg .x28) (.c 0x1d8#64)))), (⟨(some (.reg .x3)), 8#64⟩, (.ld (.bin .add (.reg .x28) (.c 0x1d0#64)))), (⟨(some (.reg .x3)), 0#64⟩, (.ld (.bin .add (.reg .x28) (.c 0x1c8#64))))], [.valid ⟨(some (.reg .x3)), 64#64⟩ 8, .ne ⟨(some (.reg .x28)), 0x208#64⟩ ⟨(some (.reg .x3)), 0#64⟩, .ne ⟨(some (.reg .x28)), 0x208#64⟩ ⟨(some (.reg .x3)), 8#64⟩, .ne ⟨(some (.reg .x28)), 0x208#64⟩ ⟨(some (.reg .x3)), 16#64⟩, .ne ⟨(some (.reg .x28)), 0x208#64⟩ ⟨(some (.reg .x3)), 24#64⟩, .ne ⟨(some (.reg .x28)), 0x208#64⟩ ⟨(some (.reg .x3)), 32#64⟩, .ne ⟨(some (.reg .x28)), 0x208#64⟩ ⟨(some (.reg .x3)), 40#64⟩, .ne ⟨(some (.reg .x28)), 0x208#64⟩ ⟨(some (.reg .x3)), 48#64⟩, .ne ⟨(some (.reg .x28)), 0x208#64⟩ ⟨(some (.reg .x3)), 56#64⟩, .valid ⟨(some (.reg .x28)), 0x208#64⟩ 8, .valid ⟨(some (.reg .x3)), 56#64⟩ 8, .ne ⟨(some (.reg .x28)), 0x200#64⟩ ⟨(some (.reg .x3)), 0#64⟩, .ne ⟨(some (.reg .x28)), 0x200#64⟩ ⟨(some (.reg .x3)), 8#64⟩, .ne ⟨(some (.reg .x28)), 0x200#64⟩ ⟨(some (.reg .x3)), 16#64⟩, .ne ⟨(some (.reg .x28)), 0x200#64⟩ ⟨(some (.reg .x3)), 24#64⟩, .ne ⟨(some (.reg .x28)), 0x200#64⟩ ⟨(some (.reg .x3)), 32#64⟩, .ne ⟨(some (.reg .x28)), 0x200#64⟩ ⟨(some (.reg .x3)), 40#64⟩, .ne ⟨(some (.reg .x28)), 0x200#64⟩ ⟨(some (.reg .x3)), 48#64⟩, .valid ⟨(some (.reg .x28)), 0x200#64⟩ 8, .valid ⟨(some (.reg .x3)), 48#64⟩ 8, .ne ⟨(some (.reg .x28)), 0x1f8#64⟩ ⟨(some (.reg .x3)), 0#64⟩, .ne ⟨(some (.reg .x28)), 0x1f8#64⟩ ⟨(some (.reg .x3)), 8#64⟩, .ne ⟨(some (.reg .x28)), 0x1f8#64⟩ ⟨(some (.reg .x3)), 16#64⟩, .ne ⟨(some (.reg .x28)), 0x1f8#64⟩ ⟨(some (.reg .x3)), 24#64⟩, .ne ⟨(some (.reg .x28)), 0x1f8#64⟩ ⟨(some (.reg .x3)), 32#64⟩, .ne ⟨(some (.reg .x28)), 0x1f8#64⟩ ⟨(some (.reg .x3)), 40#64⟩, .valid ⟨(some (.reg .x28)), 0x1f8#64⟩ 8, .valid ⟨(some (.reg .x3)), 40#64⟩ 8, .ne ⟨(some (.reg .x28)), 0x1f0#64⟩ ⟨(some (.reg .x3)), 0#64⟩, .ne ⟨(some (.reg .x28)), 0x1f0#64⟩ ⟨(some (.reg .x3)), 8#64⟩, .ne ⟨(some (.reg .x28)), 0x1f0#64⟩ ⟨(some (.reg .x3)), 16#64⟩, .ne ⟨(some (.reg .x28)), 0x1f0#64⟩ ⟨(some (.reg .x3)), 24#64⟩, .ne ⟨(some (.reg .x28)), 0x1f0#64⟩ ⟨(some (.reg .x3)), 32#64⟩, .valid ⟨(some (.reg .x28)), 0x1f0#64⟩ 8, .valid ⟨(some (.reg .x3)), 32#64⟩ 8, .ne ⟨(some (.reg .x28)), 0x1e8#64⟩ ⟨(some (.reg .x3)), 0#64⟩, .ne ⟨(some (.reg .x28)), 0x1e8#64⟩ ⟨(some (.reg .x3)), 8#64⟩, .ne ⟨(some (.reg .x28)), 0x1e8#64⟩ ⟨(some (.reg .x3)), 16#64⟩, .ne ⟨(some (.reg .x28)), 0x1e8#64⟩ ⟨(some (.reg .x3)), 24#64⟩, .valid ⟨(some (.reg .x28)), 0x1e8#64⟩ 8, .valid ⟨(some (.reg .x3)), 24#64⟩ 8, .ne ⟨(some (.reg .x28)), 0x1e0#64⟩ ⟨(some (.reg .x3)), 0#64⟩, .ne ⟨(some (.reg .x28)), 0x1e0#64⟩ ⟨(some (.reg .x3)), 8#64⟩, .ne ⟨(some (.reg .x28)), 0x1e0#64⟩ ⟨(some (.reg .x3)), 16#64⟩, .valid ⟨(some (.reg .x28)), 0x1e0#64⟩ 8, .valid ⟨(some (.reg .x3)), 16#64⟩ 8, .ne ⟨(some (.reg .x28)), 0x1d8#64⟩ ⟨(some (.reg .x3)), 0#64⟩, .ne ⟨(some (.reg .x28)), 0x1d8#64⟩ ⟨(some (.reg .x3)), 8#64⟩, .valid ⟨(some (.reg .x28)), 0x1d8#64⟩ 8, .valid ⟨(some (.reg .x3)), 8#64⟩ 8, .ne ⟨(some (.reg .x28)), 0x1d0#64⟩ ⟨(some (.reg .x3)), 0#64⟩, .valid ⟨(some (.reg .x28)), 0x1d0#64⟩ 8, .valid ⟨(some (.reg .x3)), 0#64⟩ 8, .valid ⟨(some (.reg .x28)), 0x1c8#64⟩ 8]⟩, (.c 0x1054#64), .fuel, 21, 21⟩
theorem copy : (symRun {noAlias := true} copyCode 0x1000 21) = some copy.res := by rfl

theorem triples_nat (hf : f < 412) : (triples f).toNat = 0x80000 + 72*f :=
  Nat.mod_eq_of_lt (by omega)

private theorem copy_ok (ends : s.getReg .x28 = 0x6000) (hf : f < 412)
    (dst : s.getReg .x3 = triples f) : copy.res.obligs s := by
  simp only [Result.obligs, copy.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ends, dst,
    BitVec.add_zero]
  repeat' apply And.intro
  all_goals first | decide | apply accessValid_of_nat | apply ne_of_apply_ne BitVec.toNat
  all_goals simp [BitVec.toNat_add, triples_nat hf, MEMORY_BYTES]
  all_goals try rw [Nat.mod_eq_of_lt (by omega)]
  all_goals omega

structure Exported (s t : MachineState) (f : Nat) : Prop where
  words : ∀ j : Nat, j < 9 →
    t.getMem (triples f + BitVec.ofNat 64 (8*j)) = s.getMem (BitVec.ofNat 64 (0x61c8 + 8*j))
  frame : ∀ a, (∀ j : Nat, j < 9 → a ≠ triples f + BitVec.ofNat 64 (8*j)) →
    t.getMem a = s.getMem a

theorem export_run (pc : s.pc = m.tailPC) (ends : s.getReg .x28 = 0x6000) (hf : f < 412)
    (dst : s.getReg .x3 = triples f) :
    ∃ t, Steps m.image s 21 21 t ∧ t.pc = m.tailPC + 84 ∧
      t.getReg .x3 = triples (f+1) ∧ t.getReg .x4 = s.getReg .x4 + 1 ∧
      t.getReg .x27 = s.getReg .x27 + 1 ∧ RegsPreserved [.x3,.x4,.x20,.x27] s t ∧
      Exported s t f := by
  have run := symRun_reloc copy (by decide) (copy_at m) s pc (copy_ok ends hf dst)
  refine ⟨_, run, by cases m <;> rfl, ?_, rfl, rfl,
    SymState.regsPreserved (st := copy.res.st) (by decide) s _, ?_⟩
  · change s.getReg .x3 + 72 = _
    rw [dst, triples, triples, Nat.mul_succ, ← Nat.add_assoc, BitVec.ofNat_add _ 72]
    rfl
  · have mem (a : Word) : memEval s copy.res.st.mem a =
        if a = s.getReg .x3 + 64 then s.getMem (s.getReg .x28 + 520) else
        if a = s.getReg .x3 + 56 then s.getMem (s.getReg .x28 + 512) else
        if a = s.getReg .x3 + 48 then s.getMem (s.getReg .x28 + 504) else
        if a = s.getReg .x3 + 40 then s.getMem (s.getReg .x28 + 496) else
        if a = s.getReg .x3 + 32 then s.getMem (s.getReg .x28 + 488) else
        if a = s.getReg .x3 + 24 then s.getMem (s.getReg .x28 + 480) else
        if a = s.getReg .x3 + 16 then s.getMem (s.getReg .x28 + 472) else
        if a = s.getReg .x3 + 8 then s.getMem (s.getReg .x28 + 464) else
        if a = s.getReg .x3 + 0 then s.getMem (s.getReg .x28 + 456) else s.getMem a := rfl
    simp only [dst, ends] at mem
    constructor
    · intro j hj
      change memEval s copy.res.st.mem _ = _
      rw [mem]
      interval_cases j <;> simp
    · intro a ha
      change memEval s copy.res.st.mem _ = _
      rw [mem, if_neg (show a ≠ triples f + 64 from ha 8 (by decide)),
        if_neg (show a ≠ triples f + 56 from ha 7 (by decide)),
        if_neg (show a ≠ triples f + 48 from ha 6 (by decide)),
        if_neg (show a ≠ triples f + 40 from ha 5 (by decide)),
        if_neg (show a ≠ triples f + 32 from ha 4 (by decide)),
        if_neg (show a ≠ triples f + 24 from ha 3 (by decide)),
        if_neg (show a ≠ triples f + 16 from ha 2 (by decide)),
        if_neg (show a ≠ triples f + 8 from ha 1 (by decide)),
        if_neg (show a ≠ triples f + 0 from ha 0 (by decide))]

#print axioms export_run
