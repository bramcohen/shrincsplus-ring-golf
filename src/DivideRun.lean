import DivideFacts

/-! General execution statement.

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

variable {im : Image} {s : MachineState}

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

#print axioms Alias29.U2752.DivideRun.divideCode_image
#print axioms Alias29.U2752.DivideRun.prEnd_pc
#print axioms Alias29.U2752.DivideRun.prEnd_mem
#print axioms Alias29.U2752.DivideRun.prEnd_word
#print axioms Alias29.U2752.DivideRun.prEnd_x15
#print axioms Alias29.U2752.DivideRun.prEnd_x16
#print axioms Alias29.U2752.DivideRun.prEnd_x17
#print axioms Alias29.U2752.DivideRun.prEnd_x26
#print axioms Alias29.U2752.DivideRun.prEnd_other
#print axioms Alias29.U2752.DivideRun.tr1_pc
#print axioms Alias29.U2752.DivideRun.tr1_mem
#print axioms Alias29.U2752.DivideRun.tr1_word
#print axioms Alias29.U2752.DivideRun.tr1_x18
#print axioms Alias29.U2752.DivideRun.tr1_other
#print axioms Alias29.U2752.DivideRun.zext_eq_zero
#print axioms Alias29.U2752.DivideRun.word_setPC
#print axioms Alias29.U2752.DivideRun.word_setReg
#print axioms Alias29.U2752.DivideRun.bn_reg
#print axioms Alias29.U2752.DivideRun.be_reg
#print axioms Alias29.U2752.DivideRun.bn_word
#print axioms Alias29.U2752.DivideRun.be_word
#print axioms Alias29.U2752.DivideRun.ad_word
#print axioms Alias29.U2752.DivideRun.ad_pc
#print axioms Alias29.U2752.DivideRun.ad_x11
#print axioms Alias29.U2752.DivideRun.ad_other
#print axioms Alias29.U2752.DivideRun.bn_taken
#print axioms Alias29.U2752.DivideRun.bn_fall
#print axioms Alias29.U2752.DivideRun.be_taken
#print axioms Alias29.U2752.DivideRun.be_fall
#print axioms Alias29.U2752.DivideRun.prologue_run
#print axioms Alias29.U2752.DivideRun.trim_run
end Alias29.U2752.DivideRun
