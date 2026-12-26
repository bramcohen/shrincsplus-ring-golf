import DivideMem
import VerifierImageCode
import Alias29FieldWide

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): one iteration of the image's `divide` loop body
(VerifierImageCode 112-119, D4 of the divide list), executed instruction by instruction, against
`DivideMem.divStep`. The body is `lwu x18,0(x16); slli x17,x17,32; or x17,x17,x18;
divu x18,x17,x15; remu x17,x17,x15; sw x18,0(x16); or x26,x26,x18; addi x16,x16,-4`.
Statement first: `body_step`: if `CodeAt im s.pc divideBody`, `0 < d <= 2^28`, `r < d`,
`base % 4 = 0`, `base + 4 k < 2^64`, `x15 = d`, `x16 = addrOf base k`, `x17 = r` and the word
at `x16` is accessible (`accessValid`), then there is `c` with `Steps im s 8 c (bodyEnd s)` and
* `(bodyEnd s).pc = s.pc + 32`, `x16` is `addrOf base k - 4`,
* `x17` is `ofNat ((divStep d base s k r).2)` (the remainder) and `x18` is the quotient,
* `x26` is `x26 ||| quotient`,
* the 32-bit words of `bodyEnd s` are those of `(divStep d base s k r).1`,
* the registers other than `x16, x17, x18, x26` are unchanged.
`divideBody_eq` ties `divideBody` to the image: it is `(Verifier.divide.drop 4).take 8`.
The hypotheses are jointly satisfiable: `d = 131`, `base = 0x6000`, `k = 3`, `r = 0`, memory
readable at `0x600c`. -/

namespace Alias29.U2752.DivideBody
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem Alias29.U2752.ImageUnpack Alias29.U2752.DivideMem
set_option autoImplicit false
set_option maxRecDepth 8000

open Alias29.U2752.Verifier in
def divideBody : List (BitVec 32) :=
  [reg 3 18 6 16 0, shl 17 17 32, bor 17 17 18, divu 18 17 15, remu 17 17 15,
   store 2 18 16 0, bor 26 26 18, addi 16 16 (-4)]

theorem divideBody_eq :
    divideBody = (Alias29.U2752.Verifier.divide.drop 4).take 8 := by
  rfl

theorem se0 : signExtend12 (0 : BitVec 12) = 0 := by decide

theorem se0' : signExtend12 0#12 = 0 := by decide

variable {im : Image} {s : MachineState}

def t1 (s : MachineState) := execInstrBr s (.LWU .x18 .x16 0)
def t2 (s : MachineState) := execInstrBr (t1 s) (.SLLI .x17 .x17 32)
def t3 (s : MachineState) := execInstrBr (t2 s) (.OR .x17 .x17 .x18)
def t4 (s : MachineState) := execInstrBr (t3 s) (.DIVU .x18 .x17 .x15)
def t5 (s : MachineState) := execInstrBr (t4 s) (.REMU .x17 .x17 .x15)
def t6 (s : MachineState) := execInstrBr (t5 s) (.SW .x16 .x18 0)
def t7 (s : MachineState) := execInstrBr (t6 s) (.OR .x26 .x26 .x18)
def bodyEnd (s : MachineState) := execInstrBr (t7 s) (.ADDI .x16 .x16 0xffc#12)

theorem bodyEnd_pc (s : MachineState) : (bodyEnd s).pc = s.pc + 32#64 := by
  simp only [bodyEnd, t7, t6, t5, t4, t3, t2, t1, execInstrBr]
  change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
  simp only [BitVec.add_assoc]
  rfl

theorem steps_body (hc : CodeAt im s.pc divideBody)
    (valid : accessValid (s.getReg .x16) 4 = true) :
    ∃ c, Steps im s 8 c (bodyEnd s) := by
  have f1 : fetch im s = some (.base (.LWU .x18 .x16 0)) := (hc.fetch s rfl).trans rfl
  have f2 : fetch im (t1 s) = some (.base (.SLLI .x17 .x17 32)) :=
    (hc.tail.fetch (t1 s) rfl).trans rfl
  have f3 : fetch im (t2 s) = some (.base (.OR .x17 .x17 .x18)) :=
    (hc.tail.tail.fetch (t2 s) rfl).trans rfl
  have f4 : fetch im (t3 s) = some (.base (.DIVU .x18 .x17 .x15)) :=
    (hc.tail.tail.tail.fetch (t3 s) rfl).trans rfl
  have f5 : fetch im (t4 s) = some (.base (.REMU .x17 .x17 .x15)) :=
    (hc.tail.tail.tail.tail.fetch (t4 s) rfl).trans rfl
  have f6 : fetch im (t5 s) = some (.base (.SW .x16 .x18 0)) :=
    (hc.tail.tail.tail.tail.tail.fetch (t5 s) rfl).trans rfl
  have f7 : fetch im (t6 s) = some (.base (.OR .x26 .x26 .x18)) :=
    (hc.tail.tail.tail.tail.tail.tail.fetch (t6 s) rfl).trans rfl
  have f8 : fetch im (t7 s) = some (.base (.ADDI .x16 .x16 0xffc#12)) :=
    (hc.tail.tail.tail.tail.tail.tail.tail.fetch (t7 s) rfl).trans rfl
  have e16 : (t5 s).getReg .x16 = s.getReg .x16 := by
    simp [t5, t4, t3, t2, t1, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne]
  have z : signExtend12 (0 : BitVec 12) = 0 := se0
  have s1 : ordinaryStep s (.base (.LWU .x18 .x16 0)) = some (t1 s) := by
    apply if_pos
    first
      | exact valid
      | (change accessValid (s.getReg .x16 + signExtend12 0) 4 = true
         rw [z, add_zero]; exact valid)
  have s2 : ordinaryStep (t1 s) (.base (.SLLI .x17 .x17 32)) = some (t2 s) := by
    first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have s3 : ordinaryStep (t2 s) (.base (.OR .x17 .x17 .x18)) = some (t3 s) := by
    first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have s4 : ordinaryStep (t3 s) (.base (.DIVU .x18 .x17 .x15)) = some (t4 s) := by
    first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have s5 : ordinaryStep (t4 s) (.base (.REMU .x17 .x17 .x15)) = some (t5 s) := by
    first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have s6 : ordinaryStep (t5 s) (.base (.SW .x16 .x18 0)) = some (t6 s) := by
    apply if_pos
    first
      | (rw [e16]; exact valid)
      | (change accessValid ((t5 s).getReg .x16 + signExtend12 0) 4 = true
         rw [e16, z, add_zero]; exact valid)
  have s7 : ordinaryStep (t6 s) (.base (.OR .x26 .x26 .x18)) = some (t7 s) := by
    first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have s8 : ordinaryStep (t7 s) (.base (.ADDI .x16 .x16 0xffc#12)) = some (bodyEnd s) := by
    first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  exact ⟨_, Steps.step f1 s1 (Steps.step f2 s2 (Steps.step f3 s3 (Steps.step f4 s4
    (Steps.step f5 s5 (Steps.step f6 s6 (Steps.step f7 s7 (Steps.step f8 s8 (Steps.refl _))))))))⟩

theorem getReg_setWord32 (s : MachineState) (a : Word) (v : BitVec 32) (r : Reg) :
    (s.setWord32 a v).getReg r = s.getReg r := by
  unfold MachineState.setWord32
  cases r <;> rfl

theorem getMem_setWord32_congr (s t : MachineState) (h : ∀ a, s.getMem a = t.getMem a)
    (A : Word) (V : BitVec 32) (x : Word) :
    (s.setWord32 A V).getMem x = (t.setWord32 A V).getMem x := by
  dsimp only [MachineState.setWord32]
  by_cases hx : x = alignToDword A
  · subst hx
    rw [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq, h]
  · rw [MachineState.getMem_setMem_ne hx, MachineState.getMem_setMem_ne hx, h]

theorem body_step (hc : CodeAt im s.pc divideBody) (d base k r : Nat)
    (hd0 : 0 < d) (hd : d ≤ 2 ^ 28) (hr : r < d) (hb : base % 4 = 0)
    (hk : base + 4 * k < 2 ^ 64)
    (x15 : s.getReg .x15 = BitVec.ofNat 64 d) (x16 : s.getReg .x16 = addrOf base k)
    (x17 : s.getReg .x17 = BitVec.ofNat 64 r)
    (valid : accessValid (addrOf base k) 4 = true) :
    ∃ c, Steps im s 8 c (bodyEnd s) ∧
      (bodyEnd s).pc = s.pc + 32#64 ∧
      (bodyEnd s).getReg .x16 = addrOf base k - 4#64 ∧
      (bodyEnd s).getReg .x17 = BitVec.ofNat 64 (divStep d base s k r).2 ∧
      (bodyEnd s).getReg .x18 = BitVec.ofNat 64
        ((r * 2 ^ 32 + (s.getWord32 (addrOf base k)).toNat) / d) ∧
      (bodyEnd s).getReg .x26 = s.getReg .x26 |||
        BitVec.ofNat 64 ((r * 2 ^ 32 + (s.getWord32 (addrOf base k)).toNat) / d) ∧
      (∀ a, (bodyEnd s).getWord32 a = ((divStep d base s k r).1).getWord32 a) ∧
      (∀ i, i ≠ .x16 → i ≠ .x17 → i ≠ .x18 → i ≠ .x26 → (bodyEnd s).getReg i = s.getReg i) := by
  obtain ⟨c, run⟩ := steps_body hc (by rw [x16]; exact valid)
  have limb : (s.getWord32 (addrOf base k)).toNat < 2 ^ 32 := (s.getWord32 _).isLt
  have big := step_lt_word d r _ hd hr limb
  have z : signExtend12 (0 : BitVec 12) = 0 := se0
  have rnat : (BitVec.ofNat 64 r).toNat = r := by
    rw [BitVec.toNat_ofNat]
    have h28 : (2 : ℕ) ^ 28 < 2 ^ 64 := by norm_num
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le hr (le_of_lt (lt_of_le_of_lt hd h28)))
  have dnat : (BitVec.ofNat 64 d).toNat = d := by
    rw [BitVec.toNat_ofNat]
    have h28 : (2 : ℕ) ^ 28 < 2 ^ 64 := by norm_num
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt hd h28)
  have d0 : ¬ (BitVec.ofNat 64 d == 0#64) = true := by
    intro h
    have h' := congrArg BitVec.toNat (beq_iff_eq.mp h)
    rw [dnat] at h'
    simp at h'
    omega
  -- the limb, the dividend and the two results
  obtain ⟨X, hX⟩ : ∃ X, X = r * 2 ^ 32 + (s.getWord32 (addrOf base k)).toNat := ⟨_, rfl⟩
  have Xlt : X < 2 ^ 64 := by
    rw [hX]
    exact lt_of_lt_of_le big (by norm_num)
  have hr32 : r * 2 ^ 32 < 2 ^ 64 := by
    have : r < 2 ^ 28 := lt_of_lt_of_le hr hd
    calc r * 2 ^ 32 < 2 ^ 28 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right this (by norm_num)
      _ ≤ 2 ^ 64 := by norm_num
  have a1 : (t1 s).getReg .x18 = (s.getWord32 (addrOf base k)).zeroExtend 64 := by
    simp [t1, execInstrBr, x16, z, se0', add_zero, MachineState.getReg_setReg_eq]
  have a1n : ((t1 s).getReg .x18).toNat = (s.getWord32 (addrOf base k)).toNat := by
    rw [a1, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le limb (by norm_num))
  have a2 : (t2 s).getReg .x17 = BitVec.ofNat 64 r <<< 32 := by
    simp [t2, t1, execInstrBr, x17, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
  have a2' : (t2 s).getReg .x18 = (t1 s).getReg .x18 := by
    simp [t2, execInstrBr, MachineState.getReg_setReg_ne]
  have a3 : (t3 s).getReg .x17 = (BitVec.ofNat 64 r <<< 32) ||| (t1 s).getReg .x18 := by
    simp [t3, execInstrBr, a2, a2', MachineState.getReg_setReg_eq]
  have a3n : ((t3 s).getReg .x17).toNat = X := by
    rw [hX, a3, Alias29.Images.Fields.joinNat _ _ 32 (by rw [rnat]; exact hr32) (by rw [a1n]; exact limb),
      rnat, a1n]
  have a3x15 : (t3 s).getReg .x15 = BitVec.ofNat 64 d := by
    simp [t3, t2, t1, execInstrBr, x15, MachineState.getReg_setReg_ne]
  have a3x18 : (t3 s).getReg .x18 = (t1 s).getReg .x18 := by
    simp [t3, execInstrBr, a2', MachineState.getReg_setReg_ne]
  have a4 : (t4 s).getReg .x18 = BitVec.ofNat 64 (X / d) := by
    have e : (t4 s).getReg .x18 = rv64_divu ((t3 s).getReg .x17) (BitVec.ofNat 64 d) := by
      simp [t4, execInstrBr, a3x15, MachineState.getReg_setReg_eq]
    rw [e]
    unfold rv64_divu
    rw [if_neg d0]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, a3n, dnat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self X d) Xlt)]
  have a4x17 : (t4 s).getReg .x17 = (t3 s).getReg .x17 := by
    simp [t4, execInstrBr, MachineState.getReg_setReg_ne]
  have a4x15 : (t4 s).getReg .x15 = BitVec.ofNat 64 d := by
    simp [t4, execInstrBr, a3x15, MachineState.getReg_setReg_ne]
  have a5 : (t5 s).getReg .x17 = BitVec.ofNat 64 (X % d) := by
    have e : (t5 s).getReg .x17 = rv64_remu ((t4 s).getReg .x17) (BitVec.ofNat 64 d) := by
      simp [t5, execInstrBr, a4x15, MachineState.getReg_setReg_eq]
    rw [e]
    unfold rv64_remu
    rw [if_neg d0, a4x17]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, a3n, dnat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le X d) Xlt)]
  have a5x18 : (t5 s).getReg .x18 = BitVec.ofNat 64 (X / d) := by
    rw [← a4]
    simp [t5, execInstrBr, MachineState.getReg_setReg_ne]
  have e16 : (t5 s).getReg .x16 = addrOf base k := by
    rw [← x16]
    simp [t5, t4, t3, t2, t1, execInstrBr, MachineState.getReg_setReg_ne]
  have hmem : ∀ a, (t5 s).getMem a = s.getMem a := by
    intro a
    simp [t5, t4, t3, t2, t1, execInstrBr]
  have trunc : ((t5 s).getReg .x18).truncate 32 = BitVec.ofNat 32 (X / d) := by
    rw [a5x18]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_mod_of_dvd]
  have t6eq : ∀ a, (t6 s).getWord32 a = ((divStep d base s k r).1).getWord32 a := by
    intro a
    have hw : t6 s = ((t5 s).setWord32 (addrOf base k) (BitVec.ofNat 32 (X / d))).setPC
        ((t5 s).pc + 4) := by
      simp only [t6, execInstrBr, e16, z, se0', add_zero, trunc]
    rw [hw, divStep_fst, ← hX]
    unfold MachineState.getWord32
    rw [MachineState.getMem_setPC, getMem_setWord32_congr (t5 s) s hmem]
  have t6regs : ∀ r', (t6 s).getReg r' = (t5 s).getReg r' := by
    intro r'
    simp [t6, execInstrBr, getReg_setWord32]
  have a7x26 : (t7 s).getReg .x26 = s.getReg .x26 ||| BitVec.ofNat 64 (X / d) := by
    have h26 : (t6 s).getReg .x26 = s.getReg .x26 := by
      rw [t6regs]
      simp [t5, t4, t3, t2, t1, execInstrBr, MachineState.getReg_setReg_ne]
    have h18 : (t6 s).getReg .x18 = BitVec.ofNat 64 (X / d) := by rw [t6regs, a5x18]
    simp [t7, execInstrBr, h26, h18, MachineState.getReg_setReg_eq]
  have a8x16 : (bodyEnd s).getReg .x16 = addrOf base k - 4#64 := by
    have h16 : (t7 s).getReg .x16 = addrOf base k := by
      simp [t7, execInstrBr, t6regs, e16, MachineState.getReg_setReg_ne]
    simp [bodyEnd, execInstrBr, h16, MachineState.getReg_setReg_eq, sub_eq_add_neg]
    rfl
  refine ⟨c, run, bodyEnd_pc s, a8x16, ?_, ?_, ?_, ?_, ?_⟩
  · rw [divStep_snd, ← hX]
    simp [bodyEnd, t7, execInstrBr, t6regs, a5, MachineState.getReg_setReg_ne]
  · rw [← hX]
    simp [bodyEnd, execInstrBr, t7, t6regs, a5x18, MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq]
  · rw [← hX]
    simp [bodyEnd, execInstrBr, a7x26, MachineState.getReg_setReg_ne]
  · intro a
    rw [← t6eq a]
    simp [bodyEnd, t7, execInstrBr, MachineState.getWord32, MachineState.getMem_setReg,
      MachineState.getMem_setPC]
  · intro i h16 h17 h18 h26
    have p1 : (t1 s).getReg i = s.getReg i := by
      simp [t1, execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h18)]
    have p2 : (t2 s).getReg i = (t1 s).getReg i := by
      simp [t2, execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h17)]
    have p3 : (t3 s).getReg i = (t2 s).getReg i := by
      simp [t3, execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h17)]
    have p4 : (t4 s).getReg i = (t3 s).getReg i := by
      simp [t4, execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h18)]
    have p5 : (t5 s).getReg i = (t4 s).getReg i := by
      simp [t5, execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h17)]
    have p7 : (t7 s).getReg i = (t6 s).getReg i := by
      simp [t7, execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h26)]
    have p8 : (bodyEnd s).getReg i = (t7 s).getReg i := by
      simp [bodyEnd, execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h16)]
    rw [p8, p7, t6regs, p5, p4, p3, p2, p1]

#print axioms bodyEnd_pc
#print axioms steps_body
#print axioms body_step
end Alias29.U2752.DivideBody
