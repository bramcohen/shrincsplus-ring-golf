import DivideLoop

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the four-word prologue and the four-word trim of the image's
`divide` (VerifierImageCode 112-122), D4 of the divide list, executed instruction by
instruction; with `DivideLoop.loop_run` they give the whole `divide`.
Statement first:
* `prologue_run`: from `CodeAt im s.pc prologueCode` (`ld x15,0(x12); mv x16,x11; mv x17,x0;
  mv x26,x0`) and `accessValid (x12) 8`, `Steps im s 4 c (prEnd s)` with pc `+16`,
  `x15 = s.getMem x12` (the radix word), `x16 = x11`, `x17 = 0`, `x26 = 0`, memory and the
  other registers unchanged.
* `trim_run`: from `CodeAt im s.pc trimCode` (`lwu x18,0(x11); bne x18,x0,+12; beq x11,x31,+8;
  addi x11,x11,-4`) and `accessValid (x11) 4`, some `Steps im s k c u` with pc `+16`,
  `x18` the zero-extended word at `x11`, `x11` decreased by 4 exactly when that word is zero and
  `x11 <> x31`, memory and the other registers unchanged.
* `divideCode_image`: `prologueCode ++ loopCode ++ trimCode` is `Verifier.divide` (17 words).
The hypotheses are jointly satisfiable: any readable radix word and limb, `x11 <> x31`. -/

namespace Alias29.U2752.DivideRun
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem Alias29.U2752.ImageUnpack Alias29.U2752.DivideMem
open Alias29.U2752.DivideBody Alias29.U2752.DivideLoop
set_option autoImplicit false
set_option maxRecDepth 8000

open Alias29.U2752.Verifier in
def prologueCode : List (BitVec 32) := [ld 15 12 0, mv 16 11, mv 17 0, mv 26 0]

open Alias29.U2752.Verifier in
def trimCode : List (BitVec 32) :=
  [reg 3 18 6 11 0, branch 1 18 0 3, branch 0 11 31 2, addi 11 11 (-4)]

theorem divideCode_image :
    prologueCode ++ loopCode ++ trimCode = Alias29.U2752.Verifier.divide := by rfl

variable {im : Image} {s : MachineState}

def pr1 (s : MachineState) := execInstrBr s (.LD .x15 .x12 0)
def pr2 (s : MachineState) := execInstrBr (pr1 s) (.ADDI .x16 .x11 0#12)
def pr3 (s : MachineState) := execInstrBr (pr2 s) (.ADDI .x17 .x0 0#12)
def prEnd (s : MachineState) := execInstrBr (pr3 s) (.ADDI .x26 .x0 0#12)

theorem prEnd_pc (s : MachineState) : (prEnd s).pc = s.pc + 16#64 := by
  simp only [prEnd, pr3, pr2, pr1, execInstrBr]
  change s.pc + 4#64 + 4#64 + 4#64 + 4#64 = _
  simp only [BitVec.add_assoc]
  rfl

theorem prEnd_mem (s : MachineState) (a : Word) : (prEnd s).getMem a = s.getMem a := by
  simp only [prEnd, pr3, pr2, pr1, execInstrBr, MachineState.getMem_setPC,
    MachineState.getMem_setReg]

theorem prEnd_word (s : MachineState) (a : Word) : (prEnd s).getWord32 a = s.getWord32 a := by
  rw [getWord32_eq, getWord32_eq, prEnd_mem]

theorem prEnd_x15 (s : MachineState) : (prEnd s).getReg .x15 = s.getMem (s.getReg .x12) := by
  have z := se0'
  simp [prEnd, pr3, pr2, pr1, execInstrBr, MachineState.getReg_setReg_ne, z,
    MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x15) (by decide)]

theorem prEnd_x16 (s : MachineState) : (prEnd s).getReg .x16 = s.getReg .x11 := by
  have z := se0'
  simp [prEnd, pr3, pr2, pr1, execInstrBr, MachineState.getReg_setReg_ne, z,
    MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x16) (by decide)]

theorem prEnd_x17 (s : MachineState) : (prEnd s).getReg .x17 = 0#64 := by
  have z := se0'
  simp [prEnd, pr3, pr2, pr1, execInstrBr, MachineState.getReg_setReg_ne, z]
  rfl

theorem prEnd_x26 (s : MachineState) : (prEnd s).getReg .x26 = 0#64 := by
  have z := se0'
  simp [prEnd, pr3, pr2, pr1, execInstrBr, MachineState.getReg_setReg_eq, z]
  rfl

theorem prEnd_other (s : MachineState) (i : Reg) (h15 : i ≠ .x15) (h16 : i ≠ .x16)
    (h17 : i ≠ .x17) (h26 : i ≠ .x26) : (prEnd s).getReg i = s.getReg i := by
  simp [prEnd, pr3, pr2, pr1, execInstrBr, MachineState.getReg_setReg_ne, Ne.symm h15,
    Ne.symm h16, Ne.symm h17, Ne.symm h26]

theorem prologue_run (hc : CodeAt im s.pc prologueCode)
    (valid : accessValid (s.getReg .x12) 8 = true) : ∃ c, Steps im s 4 c (prEnd s) := by
  have z := se0'
  have f1 : fetch im s = some (.base (.LD .x15 .x12 0)) := (hc.fetch s rfl).trans rfl
  have f2 : fetch im (pr1 s) = some (.base (.ADDI .x16 .x11 0#12)) :=
    (hc.tail.fetch (pr1 s) rfl).trans rfl
  have f3 : fetch im (pr2 s) = some (.base (.ADDI .x17 .x0 0#12)) :=
    (hc.tail.tail.fetch (pr2 s) rfl).trans rfl
  have f4 : fetch im (pr3 s) = some (.base (.ADDI .x26 .x0 0#12)) :=
    (hc.tail.tail.tail.fetch (pr3 s) rfl).trans rfl
  have s1 : ordinaryStep s (.base (.LD .x15 .x12 0)) = some (pr1 s) := by
    apply if_pos
    first
      | exact valid
      | (change accessValid (s.getReg .x12 + signExtend12 0) 8 = true
         rw [se0, add_zero]; exact valid)
  have s2 : ordinaryStep (pr1 s) (.base (.ADDI .x16 .x11 0#12)) = some (pr2 s) := by
    first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have s3 : ordinaryStep (pr2 s) (.base (.ADDI .x17 .x0 0#12)) = some (pr3 s) := by
    first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have s4 : ordinaryStep (pr3 s) (.base (.ADDI .x26 .x0 0#12)) = some (prEnd s) := by
    first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  exact ⟨_, .step f1 s1 (.step f2 s2 (.step f3 s3 (.step f4 s4 (.refl _))))⟩

def tr1 (s : MachineState) := execInstrBr s (.LWU .x18 .x11 0)

theorem tr1_pc (s : MachineState) : (tr1 s).pc = s.pc + 4#64 := rfl

theorem tr1_mem (s : MachineState) (a : Word) : (tr1 s).getMem a = s.getMem a := by
  simp only [tr1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]

theorem tr1_word (s : MachineState) (a : Word) : (tr1 s).getWord32 a = s.getWord32 a := by
  rw [getWord32_eq, getWord32_eq, tr1_mem]

theorem tr1_x18 (s : MachineState) :
    (tr1 s).getReg .x18 = (s.getWord32 (s.getReg .x11)).zeroExtend 64 := by
  have z := se0'
  simp [tr1, execInstrBr, MachineState.getReg_setReg_eq, z]

theorem tr1_other (s : MachineState) (i : Reg) (h : i ≠ .x18) :
    (tr1 s).getReg i = s.getReg i := by
  simp [tr1, execInstrBr, MachineState.getReg_setReg_ne, Ne.symm h]

theorem zext_eq_zero (w : BitVec 32) :
    (w.zeroExtend 64 = 0#64) ↔ w = 0#32 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth] at h1
    have hw := w.isLt
    have h2 : (0#64).toNat = 0 := rfl
    have h3 : (0#32).toNat = 0 := rfl
    rw [h2, Nat.mod_eq_of_lt (by omega)] at h1
    rw [h3]
    exact h1
  · intro h
    subst h
    rfl

theorem word_setPC (t : MachineState) (p : Word) (a : Word) :
    (t.setPC p).getWord32 a = t.getWord32 a := by
  rw [getWord32_eq, getWord32_eq, MachineState.getMem_setPC]

theorem word_setReg (t : MachineState) (r : Reg) (v : Word) (a : Word) :
    (t.setReg r v).getWord32 a = t.getWord32 a := by
  rw [getWord32_eq, getWord32_eq, MachineState.getMem_setReg]

def bn (t : MachineState) := execInstrBr t (.BNE .x18 .x0 0xc#13)
def be (t : MachineState) := execInstrBr t (.BEQ .x11 .x31 8#13)
def ad (t : MachineState) := execInstrBr t (.ADDI .x11 .x11 0xffc#12)

theorem bn_reg (t : MachineState) (i : Reg) : (bn t).getReg i = t.getReg i := by
  unfold bn; simp only [execInstrBr]; split_ifs <;> simp only [MachineState.getReg_setPC]

theorem be_reg (t : MachineState) (i : Reg) : (be t).getReg i = t.getReg i := by
  unfold be; simp only [execInstrBr]; split_ifs <;> simp only [MachineState.getReg_setPC]

theorem bn_word (t : MachineState) (a : Word) : (bn t).getWord32 a = t.getWord32 a := by
  unfold bn; simp only [execInstrBr]; split_ifs <;> simp only [word_setPC]

theorem be_word (t : MachineState) (a : Word) : (be t).getWord32 a = t.getWord32 a := by
  unfold be; simp only [execInstrBr]; split_ifs <;> simp only [word_setPC]

theorem ad_word (t : MachineState) (a : Word) : (ad t).getWord32 a = t.getWord32 a := by
  unfold ad; simp only [execInstrBr, word_setPC, word_setReg]

theorem ad_pc (t : MachineState) : (ad t).pc = t.pc + 4#64 := rfl

theorem ad_x11 (t : MachineState) : (ad t).getReg .x11 = t.getReg .x11 - 4#64 := by
  have h : signExtend12 0xffc#12 = -4#64 := by decide
  simp [ad, execInstrBr, MachineState.getReg_setReg_eq, h, BitVec.sub_eq_add_neg]

theorem ad_other (t : MachineState) (i : Reg) (h : i ≠ .x11) : (ad t).getReg i = t.getReg i := by
  simp [ad, execInstrBr, MachineState.getReg_setReg_ne, Ne.symm h]

theorem bn_taken (t : MachineState) (h : t.getReg .x18 ≠ 0#64) :
    (bn t).pc = t.pc + 12#64 := by
  have h0 : t.getReg .x0 = 0#64 := rfl
  have sx : signExtend13 0xc#13 = 12#64 := by decide
  have hb : (t.getReg .x18 != t.getReg .x0) = true := by simp [h0, h]
  unfold bn
  rw [execInstrBr, if_pos hb, ← sx]
  rfl

theorem bn_fall (t : MachineState) (h : t.getReg .x18 = 0#64) :
    (bn t).pc = t.pc + 4#64 := by
  have h0 : t.getReg .x0 = 0#64 := rfl
  have hb : ¬ (t.getReg .x18 != t.getReg .x0) = true := by simp [h0, h]
  unfold bn
  rw [execInstrBr, if_neg hb]
  rfl

theorem be_taken (t : MachineState) (h : t.getReg .x11 = t.getReg .x31) :
    (be t).pc = t.pc + 8#64 := by
  have sx : signExtend13 8#13 = 8#64 := by decide
  have hb : (t.getReg .x11 == t.getReg .x31) = true := by simp [h]
  unfold be
  rw [execInstrBr, if_pos hb, ← sx]
  rfl

theorem be_fall (t : MachineState) (h : t.getReg .x11 ≠ t.getReg .x31) :
    (be t).pc = t.pc + 4#64 := by
  have hb : ¬ (t.getReg .x11 == t.getReg .x31) = true := by simp [h]
  unfold be
  rw [execInstrBr, if_neg hb]
  rfl

theorem trim_run (hc : CodeAt im s.pc trimCode)
    (valid : accessValid (s.getReg .x11) 4 = true) :
    ∃ k c u, Steps im s k c u ∧ u.pc = s.pc + 16#64 ∧
      u.getReg .x11 = (if s.getWord32 (s.getReg .x11) = 0#32 ∧ s.getReg .x11 ≠ s.getReg .x31
        then s.getReg .x11 - 4#64 else s.getReg .x11) ∧
      u.getReg .x18 = (s.getWord32 (s.getReg .x11)).zeroExtend 64 ∧
      (∀ i, i ≠ .x11 → i ≠ .x18 → u.getReg i = s.getReg i) ∧
      (∀ a, u.getWord32 a = s.getWord32 a) := by
  have f1 : fetch im s = some (.base (.LWU .x18 .x11 0)) := (hc.fetch s rfl).trans rfl
  have f2 : fetch im (tr1 s) = some (.base (.BNE .x18 .x0 0xc#13)) :=
    (hc.tail.fetch (tr1 s) (tr1_pc s)).trans rfl
  have s1 : ordinaryStep s (.base (.LWU .x18 .x11 0)) = some (tr1 s) := by
    apply if_pos
    first
      | exact valid
      | (change accessValid (s.getReg .x11 + signExtend12 0) 4 = true
         rw [se0, add_zero]; exact valid)
  have s2 : ordinaryStep (tr1 s) (.base (.BNE .x18 .x0 0xc#13)) = some (bn (tr1 s)) := by
    change some (execInstrBr (tr1 s) (.BNE .x18 .x0 0xc#13)) = some (bn (tr1 s))
    rfl
  have x18v : (tr1 s).getReg .x18 = (s.getWord32 (s.getReg .x11)).zeroExtend 64 := tr1_x18 s
  have x11t : (tr1 s).getReg .x11 = s.getReg .x11 := tr1_other s _ (by decide)
  have x31t : (tr1 s).getReg .x31 = s.getReg .x31 := tr1_other s _ (by decide)
  by_cases hz : s.getWord32 (s.getReg .x11) = 0#32
  · have hz18 : (tr1 s).getReg .x18 = 0#64 := by rw [x18v, hz]; rfl
    have pb : (bn (tr1 s)).pc = s.pc + 8#64 := by
      rw [bn_fall _ hz18, tr1_pc, BitVec.add_assoc]; rfl
    have f3 : fetch im (bn (tr1 s)) = some (.base (.BEQ .x11 .x31 8#13)) :=
      (hc.tail.tail.fetch (bn (tr1 s))
        (by rw [pb, BitVec.add_assoc]; rfl)).trans rfl
    have s3 : ordinaryStep (bn (tr1 s)) (.base (.BEQ .x11 .x31 8#13)) =
        some (be (bn (tr1 s))) := by
      change some (execInstrBr (bn (tr1 s)) (.BEQ .x11 .x31 8#13)) = some (be (bn (tr1 s)))
      rfl
    have x11b : (bn (tr1 s)).getReg .x11 = s.getReg .x11 := by rw [bn_reg, x11t]
    have x31b : (bn (tr1 s)).getReg .x31 = s.getReg .x31 := by rw [bn_reg, x31t]
    by_cases hq : s.getReg .x11 = s.getReg .x31
    · refine ⟨3, _, be (bn (tr1 s)), .step f1 s1 (.step f2 s2 (.step f3 s3 (.refl _))), ?_,
        ?_, ?_, ?_, ?_⟩
      · rw [be_taken _ (by rw [x11b, x31b]; exact hq), pb, BitVec.add_assoc]; rfl
      · rw [be_reg, bn_reg, x11t, if_neg (fun h => h.2 hq)]
      · rw [be_reg, bn_reg, x18v]
      · intro i i1 i2
        rw [be_reg, bn_reg, tr1_other s i i2]
      · intro a; rw [be_word, bn_word, tr1_word]
    · have pe : (be (bn (tr1 s))).pc = s.pc + 12#64 := by
        rw [be_fall _ (by rw [x11b, x31b]; exact hq), pb, BitVec.add_assoc]; rfl
      have f4 : fetch im (be (bn (tr1 s))) = some (.base (.ADDI .x11 .x11 0xffc#12)) :=
        (hc.tail.tail.tail.fetch (be (bn (tr1 s)))
          (by rw [pe]; bv_omega)).trans rfl
      have s4 : ordinaryStep (be (bn (tr1 s))) (.base (.ADDI .x11 .x11 0xffc#12)) =
          some (ad (be (bn (tr1 s)))) := by
        first
          | rfl
          | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
          | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
      refine ⟨4, _, ad (be (bn (tr1 s))),
        .step f1 s1 (.step f2 s2 (.step f3 s3 (.step f4 s4 (.refl _)))), ?_, ?_, ?_, ?_, ?_⟩
      · rw [ad_pc, pe, BitVec.add_assoc]; rfl
      · rw [ad_x11, be_reg, bn_reg, x11t, if_pos ⟨hz, hq⟩]
      · rw [ad_other _ _ (by decide), be_reg, bn_reg, x18v]
      · intro i i1 i2
        rw [ad_other _ _ i1, be_reg, bn_reg, tr1_other s i i2]
      · intro a; rw [ad_word, be_word, bn_word, tr1_word]
  · have hnz : (tr1 s).getReg .x18 ≠ 0#64 := by
      rw [x18v]; exact fun h => hz ((zext_eq_zero _).mp h)
    refine ⟨2, _, bn (tr1 s), .step f1 s1 (.step f2 s2 (.refl _)), ?_, ?_, ?_, ?_, ?_⟩
    · rw [bn_taken _ hnz, tr1_pc, BitVec.add_assoc]; rfl
    · rw [bn_reg, x11t, if_neg (fun h => hz h.1)]
    · rw [bn_reg, x18v]
    · intro i i1 i2
      rw [bn_reg, tr1_other s i i2]
    · intro a; rw [bn_word, tr1_word]

#print axioms prologue_run
#print axioms trim_run
end Alias29.U2752.DivideRun
