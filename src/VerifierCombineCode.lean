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

abbrev test64.res : Result := eval% ((symRun {} (part 0 2) 4096 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem test64 : (symRun {} (part 0 2) 4096 2) = some test64.res := Eq.refl (some test64.res)
#print axioms test64
abbrev bodyWide.res : Result := eval% ((symRun {} (part 2 9) 4096 9).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem bodyWide : (symRun {} (part 2 9) 4096 9) = some bodyWide.res := Eq.refl (some bodyWide.res)
#print axioms bodyWide
abbrev test0.res : Result := eval% ((symRun {} (part 11 1) 4096 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem test0 : (symRun {} (part 11 1) 4096 1) = some test0.res := Eq.refl (some test0.res)
#print axioms test0
abbrev bodyTop.res : Result := eval% ((symRun {} (part 12 7) 4096 7).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem bodyTop : (symRun {} (part 12 7) 4096 7) = some bodyTop.res := Eq.refl (some bodyTop.res)
#print axioms bodyTop
abbrev bodyNonce.res : Result := eval% ((symRun {} (part 19 3) 4096 3).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem bodyNonce : (symRun {} (part 19 3) 4096 3) = some bodyNonce.res := Eq.refl (some bodyNonce.res)
#print axioms bodyNonce
abbrev stores.res : Result := eval% ((symRun {} (part 22 6) 4096 6).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem stores : (symRun {} (part 22 6) 4096 6) = some stores.res := Eq.refl (some stores.res)
#print axioms stores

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
