import VerifierImageCode
import VerifierCombineWords

/-! Follow both unsigned-width tests and the two jumps to the four
stores. Each symbolic execution witness is for a slice of combine. -/

namespace Alias29.U2752.Verifier.Combine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

def part (i n : Nat) := (combine.drop i).take n

abbrev test64.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 64#64) }, [], []⟩, (.ite .ltu (.reg .x21) (.c 64#64) (.c 0x102c#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem test64 : (symRun {} (part 0 2) 4096 2) = some test64.res := by rfl
abbrev bodyWide.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sub (.c 128#64) (.reg .x21))
  let e1 : E := (.bin .sub (.reg .x21) (.reg .x5))
  let e2 : E := (.bin .sll (.reg .x17) e1)
  ⟨⟨{ RegFile.init with r6 := e0, r7 := e2, r24 := (.bin .or (.bin .srl (.bin .sll (.reg .x24) e0) e0) e2), r25 := (.bin .srl (.reg .x17) e0) }, [], []⟩, (.c 0x1050#64), .jump, 9, 9⟩
theorem bodyWide : (symRun {} (part 2 9) 4096 9) = some bodyWide.res := by rfl
abbrev test0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .eq (.reg .x21) (.c 0#64) (.c 0x1020#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem test0 : (symRun {} (part 11 1) 4096 1) = some test0.res := by rfl
abbrev bodyTop.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x17) (.c 62#64))
  ⟨⟨{ RegFile.init with r6 := e0, r23 := (.bin .or (.bin .srl (.bin .sll (.reg .x23) (.c 2#64)) (.c 2#64)) e0), r24 := (.bin .srl (.reg .x17) (.c 2#64)), r25 := (.c 0#64) }, [], []⟩, (.c 0x1028#64), .jump, 7, 7⟩
theorem bodyTop : (symRun {} (part 12 7) 4096 7) = some bodyTop.res := by rfl
abbrev bodyNonce.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r23 := (.reg .x17), r24 := (.c 0#64), r25 := (.c 0#64) }, [], []⟩, (.c 0x100c#64), .fuel, 3, 3⟩
theorem bodyNonce : (symRun {} (part 19 3) 4096 3) = some bodyNonce.res := by rfl
abbrev stores.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r12 := (.bin .add (.reg .x12) (.c 32#64)), r13 := (.bin .add (.reg .x13) (.c 32#64)) }, [(⟨(some (.reg .x13)), 24#64⟩, (.reg .x22)), (⟨(some (.reg .x13)), 16#64⟩, (.reg .x25)), (⟨(some (.reg .x13)), 8#64⟩, (.reg .x24)), (⟨(some (.reg .x13)), 0#64⟩, (.reg .x23))], [.valid ⟨(some (.reg .x13)), 24#64⟩ 8, .valid ⟨(some (.reg .x13)), 16#64⟩ 8, .valid ⟨(some (.reg .x13)), 8#64⟩ 8, .valid ⟨(some (.reg .x13)), 0#64⟩ 8]⟩, (.c 0x1018#64), .fuel, 6, 6⟩
theorem stores : (symRun {} (part 22 6) 4096 6) = some stores.res := by rfl

def width (s : MachineState) := (s.getReg .x21).toNat

def field (s : MachineState) :=
  value (width s) (s.getReg .x23) (s.getReg .x24) (s.getReg .x17)

def beforeStores (n : Nat) := if n = 0 then 6 else if n = 62 then 10 else 11

def scratch : List Reg := [.x5,.x6,.x7,.x23,.x24,.x25]

structure Prepared (s u : MachineState) : Prop where
  pc : u.pc = s.pc + 88
  result : limbs (u.getReg .x23) (u.getReg .x24) (u.getReg .x25) = field s
  regs : RegsPreserved scratch s u
  mem : u.mem = s.mem

variable {im : Image} {s : MachineState}

private def tested (s : MachineState) (off : Word) :=
  test64.res.st.toState s (s.pc + off)

private theorem dispatch (hc : CodeAt im s.pc combine) :
    Steps im s 2 2 (tested s (if width s < 64 then 44 else 8)) := by
  have start : CodeAt im s.pc (part 0 2) := by
    have h := CodeAt.sub hc 0 2 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at h
    exact h
  have run := symRun_reloc test64 rfl start s rfl trivial
  have pc : test64.res.pc.eval s = if width s < 64 then 4140 else 4104 := by
    change (if (s.getReg .x21).ult (64 : Word) then 4140 else 4104) = _
    simp only [BitVec.ult, decide_eq_true_eq]
    rfl
  rw [pc] at run
  split <;> rename_i h
  · rw [if_pos h, bv_reloc_eq _ 4140 44 rfl] at run
    exact run
  · rw [if_neg h, bv_reloc_eq _ 4104 8 rfl] at run
    exact run

private theorem small (hc : CodeAt im s.pc combine) (hs : width s < 64) :
    Steps im s 3 3 (test0.res.st.toState (tested s 44)
      (s.pc + if width s = 0 then 76 else 48)) := by
  have first := dispatch hc
  rw [if_pos hs] at first
  have run := symRun_reloc test0 rfl (CodeAt.sub hc 11 1 (by decide)) (tested s 44) rfl trivial
  have pc : test0.res.pc.eval (tested s 44) = if width s = 0 then 4128 else 4100 := by
    change (if s.getReg .x21 == (0 : Word) then 4128 else 4100) = _
    simp only [beq_iff_eq, ← BitVec.toNat_inj]
    rfl
  rw [pc] at run
  split <;> rename_i h
  · rw [if_pos h, bv_reloc_off _ _ _ 76 rfl] at run
    exact first.trans run
  · rw [if_neg h, bv_reloc_off _ _ _ 48 rfl] at run
    exact first.trans run

/-- Execute the prefix ending just before the first SD. -/
theorem prepare (hc : CodeAt im s.pc combine) (hw : Width (width s)) :
    ∃ u, Steps im s (beforeStores (width s)) (beforeStores (width s)) u ∧ Prepared s u := by
  rcases hw with h | h | ⟨h, bound⟩
  · have first := small hc (by omega)
    rw [if_pos h] at first
    let t := test0.res.st.toState (tested s 44) (s.pc + 76)
    have run := symRun_reloc bodyNonce rfl (CodeAt.sub hc 19 3 (by decide)) t rfl trivial
    rw [h]
    refine ⟨_, first.trans run, bv_reloc_off _ _ 4108 _ rfl, ?_, ?_, rfl⟩
    · rw [field, h]
      exact nonce (s.getReg .x23) (s.getReg .x24) (s.getReg .x17)
    · intro r hr
      cases r <;> first | exact absurd hr (by decide) | rfl
  · have first := small hc (by omega)
    rw [if_neg (by omega : width s ≠ 0)] at first
    let t := test0.res.st.toState (tested s 44) (s.pc + 48)
    have run := symRun_reloc bodyTop rfl (CodeAt.sub hc 12 7 (by decide)) t rfl trivial
    rw [h]
    refine ⟨_, first.trans run, bv_reloc_off _ _ 4136 _ rfl, ?_, ?_, rfl⟩
    · rw [field, h]
      exact top (s.getReg .x23) (s.getReg .x24) (s.getReg .x17)
    · intro r hr
      cases r <;> first | exact absurd hr (by decide) | rfl
  · have first := dispatch hc
    rw [if_neg (by omega : ¬ width s < 64)] at first
    have run := symRun_reloc bodyWide rfl (CodeAt.sub hc 2 9 (by decide)) (tested s 8) rfl trivial
    rw [beforeStores, if_neg (by omega : width s ≠ 0), if_neg (by omega : width s ≠ 62)]
    refine ⟨_, first.trans run, bv_reloc_off _ _ 4176 _ rfl, ?_, ?_, rfl⟩
    · exact wide (s.getReg .x23) (s.getReg .x24) (s.getReg .x17) (s.getReg .x21) h bound
    · intro r hr
      cases r <;> first | exact absurd hr (by decide) | rfl

#print axioms prepare
end Alias29.U2752.Verifier.Combine
