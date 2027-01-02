import PackHorner2752

/-! The 26-limb update in the signing image, including the range guard,
final carry check and return through x31. -/

namespace Alias29.U2752.Signer.PackHorner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option exponentiation.threshold 4096

variable {s t : MachineState}

def update (s : MachineState) :=
  high s * (s.getReg .x7).toNat + (s.getReg .x14).toNat

private theorem guard (pc : s.pc = 27032) :
    Steps image s 1 1 (s.setPC
      (if (s.getReg .x14).toNat < (s.getReg .x7).toNat then 27036 else 26844)) := by
  have ins : fetch image s = some (.base (.BGEU .x14 .x7 (-188))) :=
    (CodeAt.fetch_at code_at 0 _ rfl s (by simpa using pc)).trans rfl
  refine Steps.step ins ?_ (.refl _)
  rw [classify_sound (m := .branch .geu .x14 .x7 (-188)) rfl, Micro.exec,
    CmpOp.eval, BitVec.ult_eq_decide, pc]
  split_ifs <;> simp_all

theorem invalid (pc : s.pc = 27032) (bad : (s.getReg .x7).toNat ≤ (s.getReg .x14).toNat) :
    Steps image s 1 1 (s.setPC 26844) := by
  simpa only [if_neg (Nat.not_lt.mpr bad)] using guard pc

theorem accumulate (pc : s.pc = 27032) (base : s.getReg .x5 = 0x72000)
    (stop : s.getReg .x8 = 0x720d0) (digit : (s.getReg .x14).toNat < (s.getReg .x7).toNat) :
    ∃ t, Steps image s 236 392 t ∧ t.pc = 27076 ∧ t.getReg .x16 = 0x720d0 ∧
      Written s t 0x72000 26 := by
  have first := guard pc
  rw [if_pos digit] at first
  let u := s.setPC 27036
  have ins : fetch image u = some (.base (.ADDI .x16 .x5 0)) :=
    (CodeAt.fetch_at code_at 1 _ rfl u rfl).trans rfl
  let v := (u.setReg .x16 0x72000).setPC 27040
  have copy : Steps image u 1 1 v := by
    refine Steps.step ins ?_ (.refl _)
    rw [classify_sound (m := .alu .x16 .add (.reg .x5) (.imm 0#64)) rfl, Micro.exec,
      Src.eval, Src.eval, BinOp.eval, BitVec.add_zero, show u.getReg .x5 = 0x72000 from base]
    rfl
  have regs : RegsPreserved clobbered s v := by
    intro r hr
    cases r <;> first | rfl | exact absurd (by decide) hr
  obtain ⟨t, steps, done, end', out⟩ := loop (s := v) (a := 0x72000) (n := 26)
    rfl rfl stop (by decide) (by decide)
  refine ⟨t, (first.trans copy).trans steps, done, end',
    regs.trans out.regs (fun _ h => h) (fun _ h => h), out.frame, ?_⟩
  have eq : limbs v 0x72000 26 = limbs s 0x72000 26 :=
    limbs_congr (by decide) (fun _ _ _ => rfl)
  have val := out.value
  rw [eq] at val
  exact val

theorem Written.split (out : Written s t 0x72000 26) :
    (t.getReg .x14).toNat = update s / 2^(64*26) ∧ high t = update s % 2^(64*26) := by
  have e : high t + 2^(64*26)*(t.getReg .x14).toNat = update s := out.value
  rw [← e, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (high_lt t), Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (high_lt t)]
  exact ⟨rfl,rfl⟩

private theorem check (pc : t.pc = 27076) :
    Steps image t 1 1 (t.setPC (if t.getReg .x14 = 0 then 27080 else 26844)) := by
  have ins : fetch image t = some (.base (.BNE .x14 .x0 (-232))) :=
    (CodeAt.fetch_at code_at 11 _ rfl t pc).trans rfl
  refine Steps.step ins ?_ (.refl _)
  rw [classify_sound (m := .branch .ne .x14 .x0 (-232)) rfl, Micro.exec,
    CmpOp.eval, pc, if_congr bne_iff_ne rfl rfl, ite_not]
  rfl

private theorem ret (pc : t.pc = 27080) (link : (t.getReg .x31).toNat % 2 = 0) :
    Steps image t 1 1 (t.setPC (t.getReg .x31)) := by
  have ins : fetch image t = some (.base (.JALR .x0 .x31 0)) :=
    (CodeAt.fetch_at code_at 12 _ rfl t pc).trans rfl
  refine Steps.step ins ?_ (.refl _)
  have align : t.getReg .x31 &&& ~~~1#64 = t.getReg .x31 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases e : i = 0
    · subst i
      have low : (t.getReg .x31).getLsbD 0 = false := by
        rw [BitVec.getLsbD, Nat.testBit_zero]
        simp [link]
      rw [BitVec.getLsbD_and, low, Bool.false_and]
    · simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      simp [e]
  rw [classify_sound (m := .jalr .x0 .x31 0#64) rfl, Micro.exec, BitVec.add_zero, align]
  rfl

/-- A valid digit can still overflow the 26-word accumulator. The
machine has stored the remainder when it takes this failure branch. -/
theorem overflow (pc : s.pc = 27032) (base : s.getReg .x5 = 0x72000)
    (stop : s.getReg .x8 = 0x720d0) (digit : (s.getReg .x14).toNat < (s.getReg .x7).toNat)
    (full : 2^(64*26) ≤ update s) :
    ∃ t, Steps image s 237 393 t ∧ t.pc = 26844 ∧
      high t = update s % 2^(64*26) ∧ (t.getReg .x14).toNat = update s / 2^(64*26) ∧
      Written s t 0x72000 26 := by
  obtain ⟨u, steps, done, -, out⟩ := accumulate pc base stop digit
  obtain ⟨hi,lo⟩ := out.split
  have ne : u.getReg .x14 ≠ 0 := by
    intro zero
    have pos := Nat.div_pos full (by decide)
    rw [← hi, zero] at pos
    exact absurd pos (by decide)
  have branch := check done
  rw [if_neg ne] at branch
  refine ⟨_, steps.trans branch, rfl, lo, hi, ?_, out.frame, out.value⟩
  intro r h
  exact MachineState.getReg_setPC.trans (out.regs r h)

structure Done (s t : MachineState) : Prop where
  pc : t.pc = s.getReg .x31
  value : high t = update s
  carry : t.getReg .x14 = 0
  cursor : t.getReg .x16 = 0x720d0
  regs : RegsPreserved clobbered s t
  frame : ∀ z : Word, z.toNat < 0x72000 ∨ 0x720d0 ≤ z.toNat → t.getMem z = s.getMem z

/-- Complete successful Horner call, including the digit guard and JALR. -/
theorem run (pc : s.pc = 27032) (base : s.getReg .x5 = 0x72000)
    (stop : s.getReg .x8 = 0x720d0) (digit : (s.getReg .x14).toNat < (s.getReg .x7).toNat)
    (fits : update s < 2^(64*26)) (link : (s.getReg .x31).toNat % 2 = 0) :
    ∃ t, Steps image s 238 394 t ∧ Done s t := by
  obtain ⟨u, steps, done, end', out⟩ := accumulate pc base stop digit
  obtain ⟨hi,lo⟩ := out.split
  have zero : u.getReg .x14 = 0 :=
    BitVec.eq_of_toNat_eq (hi.trans (Nat.div_eq_of_lt fits))
  rw [Nat.mod_eq_of_lt fits] at lo
  have branch := check done
  rw [if_pos zero] at branch
  let v := u.setPC 27080
  have eq : v.getReg .x31 = s.getReg .x31 := out.regs .x31 (by decide)
  have back := ret (t := v) rfl (by rw [eq]; exact link)
  refine ⟨_, (steps.trans branch).trans back, eq, lo, zero, end', ?_, out.frame⟩
  intro r h
  rw [MachineState.getReg_setPC, show v = u.setPC 27080 from rfl, MachineState.getReg_setPC]
  exact out.regs r h

end Alias29.U2752.Signer.PackHorner
