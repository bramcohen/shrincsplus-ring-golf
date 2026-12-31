import ExtractFacts
import DivideRun

/-! General execution statement.

New module (no old counterpart): the straight-line `extract` of the image's `expand` loop
(VerifierImageCode 120-126), unpack step 3, executed instruction by instruction.
Statement first: `extract_run`: from `CodeAt im s.pc extractCode` (18 words: `ld x19,8(x12);
ld x21,16(x12); ld x22,24(x12); andi x20,x19,63; srli x19,x19,6; slli x19,x19,3; addi x19,x19,80;
ld x23,0(x19); ld x24,8(x19); beq x20,x0,+36; sub x6,x0,x20; ld x7,16(x19); srl x23,x23,x20;
sll x8,x24,x6; or x23,x23,x8; srl x24,x24,x20; sll x7,x7,x6; or x24,x24,x7`) and the
accessibility of the loads (`x12+8`, `x12+16`, `x12+24`, `aA s`, `aA s + 8`, and `aA s + 16` when
the offset is nonzero), some `Steps im s k c u` with `u.pc = s.pc + 72`, where, with
`a = getMem (x12+8)`, `o = a &&& 63`, `aA s = ((a >>> 6) <<< 3) + 80` and `lo, mid, hi` the three
doublewords at `aA s`, `+8`, `+16`:
`x19 = aA s`, `x20 = o`, `x21`, `x22` the doublewords at `x12+16`, `x12+24`,
`x23 = lo` and `x24 = mid` if `o = 0`, else `x23 = (lo >>> o) ||| (mid <<< (0 - o))` and
`x24 = (mid >>> o) ||| (hi <<< (0 - o))` (shift amounts taken mod 64 as the machine does);
the stored words and the registers other than `x6 x7 x8 x19..x24` are unchanged.
`extractCode_image`: it is `Verifier.extract`. The hypotheses are jointly satisfiable: readable
descriptor and strip words, any `o`. -/

namespace Alias29.U2752.ExtractRun
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem Alias29.U2752.ImageUnpack Alias29.U2752.DivideMem
open Alias29.U2752.DivideBody Alias29.U2752.DivideRun
set_option autoImplicit false
set_option maxRecDepth 8000

variable {im : Image} {s : MachineState}

attribute [local simp] q1_eq q2_eq q3_eq q4_eq q5_eq q6_eq q7_eq q8_eq q9_eq q11_eq q12_eq q13_eq
  q14_eq q15_eq q16_eq q17_eq q18_eq ex_ld ex_andi ex_srli ex_slli ex_addi ex_sub ex_srl ex_sll
  ex_or gs_eq gs_ne gs_mem gs_pc hx0 q10_reg q10_mem sx8 sx16 sx24 sx0 sx63 sx80 aA aW oo
  BitVec.add_zero add_zero MachineState.getReg_setReg_ne MachineState.getReg_setReg_eq

theorem extract_run (hc : CodeAt im s.pc extractCode)
    (v1 : accessValid (s.getReg .x12 + 8#64) 8 = true)
    (v2 : accessValid (s.getReg .x12 + 16#64) 8 = true)
    (v3 : accessValid (s.getReg .x12 + 24#64) 8 = true)
    (v4 : accessValid (aA s) 8 = true) (v5 : accessValid (aA s + 8#64) 8 = true)
    (v6 : oo s ≠ 0#64 → accessValid (aA s + 16#64) 8 = true) :
    ∃ k c u, Steps im s k c u ∧ u.pc = s.pc + 72#64 ∧
      u.getReg .x19 = aA s ∧ u.getReg .x20 = oo s ∧
      u.getReg .x21 = s.getMem (s.getReg .x12 + 16#64) ∧
      u.getReg .x22 = s.getMem (s.getReg .x12 + 24#64) ∧
      u.getReg .x23 = (if oo s = 0#64 then s.getMem (aA s) else
        (s.getMem (aA s) >>> ((oo s).toNat % 64)) |||
          (s.getMem (aA s + 8#64) <<< ((0#64 - oo s).toNat % 64))) ∧
      u.getReg .x24 = (if oo s = 0#64 then s.getMem (aA s + 8#64) else
        (s.getMem (aA s + 8#64) >>> ((oo s).toNat % 64)) |||
          (s.getMem (aA s + 16#64) <<< ((0#64 - oo s).toNat % 64))) ∧
      (∀ i, i ≠ .x6 → i ≠ .x7 → i ≠ .x8 → i ≠ .x19 → i ≠ .x20 → i ≠ .x21 → i ≠ .x22 →
        i ≠ .x23 → i ≠ .x24 → u.getReg i = s.getReg i) ∧
      (∀ p, u.getMem p = s.getMem p) := by
  have x12_1 : (q1 s).getReg .x12 = s.getReg .x12 := by simp
  have x12_2 : (q2 s).getReg .x12 = s.getReg .x12 := by simp
  have x19_7 : (q7 s).getReg .x19 = aA s := by simp
  have x19_8 : (q8 s).getReg .x19 = aA s := by simp
  have p1 : (q1 s).pc = s.pc + 4#64 := by simp <;> bv_omega
  have p2 : (q2 s).pc = s.pc + 4#64 + 4#64 := by simp <;> bv_omega
  have p3 : (q3 s).pc = s.pc + 4#64 + 4#64 + 4#64 := by simp <;> bv_omega
  have p4 : (q4 s).pc = s.pc + 4#64 + 4#64 + 4#64 + 4#64 := by simp <;> bv_omega
  have p5 : (q5 s).pc = s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 := by simp <;> bv_omega
  have p6 : (q6 s).pc = s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 := by simp <;> bv_omega
  have p7 : (q7 s).pc = s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 := by simp <;> bv_omega
  have p8 : (q8 s).pc = s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 := by simp <;> bv_omega
  have f1 : fetch im s = some (.base (.LD .x19 .x12 8#12)) := (hc.fetch s rfl).trans rfl
  have f2 : fetch im (q1 s) = some (.base (.LD .x21 .x12 16#12)) :=
    (hc.tail.fetch (q1 s) p1).trans rfl
  have f3 : fetch im (q2 s) = some (.base (.LD .x22 .x12 24#12)) :=
    (hc.tail.tail.fetch (q2 s) p2).trans rfl
  have f4 : fetch im (q3 s) = some (.base (.ANDI .x20 .x19 63#12)) :=
    (hc.tail.tail.tail.fetch (q3 s) p3).trans rfl
  have f5 : fetch im (q4 s) = some (.base (.SRLI .x19 .x19 6#6)) :=
    (hc.tail.tail.tail.tail.fetch (q4 s) p4).trans rfl
  have f6 : fetch im (q5 s) = some (.base (.SLLI .x19 .x19 3#6)) :=
    (hc.tail.tail.tail.tail.tail.fetch (q5 s) p5).trans rfl
  have f7 : fetch im (q6 s) = some (.base (.ADDI .x19 .x19 80#12)) :=
    (hc.tail.tail.tail.tail.tail.tail.fetch (q6 s) p6).trans rfl
  have f8 : fetch im (q7 s) = some (.base (.LD .x23 .x19 0#12)) :=
    (hc.tail.tail.tail.tail.tail.tail.tail.fetch (q7 s) p7).trans rfl
  have f9 : fetch im (q8 s) = some (.base (.LD .x24 .x19 8#12)) :=
    (hc.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q8 s) p8).trans rfl
  have f10 : fetch im (q9 s) = some (.base (.BEQ .x20 .x0 36#13)) :=
    (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q9 s) (q9_pc s)).trans rfl
  have s1 : ordinaryStep s (.base (.LD .x19 .x12 8#12)) = some (q1 s) :=
    (ld_ok s _ _ _ _ v1 (by rw [sx8])).trans (by rw [q1_eq])
  have s2 : ordinaryStep (q1 s) (.base (.LD .x21 .x12 16#12)) = some (q2 s) :=
    (ld_ok (q1 s) _ _ _ _ v2 (by rw [sx16, x12_1])).trans (by rw [q2_eq])
  have s3 : ordinaryStep (q2 s) (.base (.LD .x22 .x12 24#12)) = some (q3 s) :=
    (ld_ok (q2 s) _ _ _ _ v3 (by rw [sx24, x12_2])).trans (by rw [q3_eq])
  have s4 : ordinaryStep (q3 s) (.base (.ANDI .x20 .x19 63#12)) = some (q4 s) := by
    rw [q4_eq]; first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have s5 : ordinaryStep (q4 s) (.base (.SRLI .x19 .x19 6#6)) = some (q5 s) := by
    rw [q5_eq]; first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have s6 : ordinaryStep (q5 s) (.base (.SLLI .x19 .x19 3#6)) = some (q6 s) := by
    rw [q6_eq]; first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have s7 : ordinaryStep (q6 s) (.base (.ADDI .x19 .x19 80#12)) = some (q7 s) := by
    rw [q7_eq]; first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have s8 : ordinaryStep (q7 s) (.base (.LD .x23 .x19 0#12)) = some (q8 s) :=
    (ld_ok (q7 s) _ _ _ _ v4 (by rw [sx0, x19_7, BitVec.add_zero])).trans (by rw [q8_eq])
  have s9 : ordinaryStep (q8 s) (.base (.LD .x24 .x19 8#12)) = some (q9 s) :=
    (ld_ok (q8 s) _ _ _ _ v5 (by rw [sx8, x19_8])).trans (by rw [q9_eq])
  have s10 : ordinaryStep (q9 s) (.base (.BEQ .x20 .x0 36#13)) = some (q10 s) := by
    rw [q10_eq]
    change some (execInstrBr (q9 s) (.BEQ .x20 .x0 36#13)) = some (execInstrBr (q9 s) _)
    rfl
  have pre := Steps.step f1 s1 (.step f2 s2 (.step f3 s3 (.step f4 s4 (.step f5 s5
    (.step f6 s6 (.step f7 s7 (.step f8 s8 (.step f9 s9 (.step f10 s10 (.refl _))))))))))
  by_cases ho : oo s = 0#64
  · refine ⟨_, _, q10 s, pre, q10_taken s ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [q10_reg]; exact q9_x19
    · rw [q10_reg]; exact q9_x20
    · rw [q10_reg]; exact q9_x21
    · rw [q10_reg]; exact q9_x22
    · rw [q10_reg, q9_x23, if_pos ho]
    · rw [q10_reg, q9_x24, if_pos ho]
    · intro i h6 h7 h8 h19 h20 h21 h22 h23 h24
      exact q10_other i h6 h7 h8 h19 h20 h21 h22 h23 h24
    · intro p; exact q10_mem' s p
  · have pf := q10_fall s ho
    have h11 := (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q10 s)
        (pcT10 _ _ pf))
    have f11 : fetch im (q10 s) = some (.base (.SUB .x6 .x0 .x20)) := by
      rw [h11]; try rfl
    have p11 : (q11 s).pc = s.pc + 44#64 :=
      (q11_pc s).trans (pc_add4 _ _ 40 44 pf rfl)
    have p12 : (q12 s).pc = s.pc + 48#64 :=
      (q12_pc s).trans (pc_add4 _ _ 44 48 p11 rfl)
    have p13 : (q13 s).pc = s.pc + 52#64 :=
      (q13_pc s).trans (pc_add4 _ _ 48 52 p12 rfl)
    have p14 : (q14 s).pc = s.pc + 56#64 :=
      (q14_pc s).trans (pc_add4 _ _ 52 56 p13 rfl)
    have p15 : (q15 s).pc = s.pc + 60#64 :=
      (q15_pc s).trans (pc_add4 _ _ 56 60 p14 rfl)
    have p16 : (q16 s).pc = s.pc + 64#64 :=
      (q16_pc s).trans (pc_add4 _ _ 60 64 p15 rfl)
    have p17 : (q17 s).pc = s.pc + 68#64 :=
      (q17_pc s).trans (pc_add4 _ _ 64 68 p16 rfl)
    have x19_11 := q11_x19 (s := s)
    have h12 := (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q11 s)
        (pcT11 _ _ p11))
    have f12 : fetch im (q11 s) = some (.base (.LD .x7 .x19 16#12)) := by
      rw [h12]; try rfl
    have h13 := (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q12 s)
        (pcT12 _ _ p12))
    have f13 : fetch im (q12 s) = some (.base (.SRL .x23 .x23 .x20)) := by
      rw [h13]; try rfl
    have h14 := (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q13 s)
        (pcT13 _ _ p13))
    have f14 : fetch im (q13 s) = some (.base (.SLL .x8 .x24 .x6)) := by
      rw [h14]; try rfl
    have h15 := (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q14 s)
        (pcT14 _ _ p14))
    have f15 : fetch im (q14 s) = some (.base (.OR .x23 .x23 .x8)) := by
      rw [h15]; try rfl
    have h16 := (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch
        (q15 s) (pcT15 _ _ p15))
    have f16 : fetch im (q15 s) = some (.base (.SRL .x24 .x24 .x20)) := by
      rw [h16]; try rfl
    have h17 := (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch
        (q16 s) (pcT16 _ _ p16))
    have f17 : fetch im (q16 s) = some (.base (.SLL .x7 .x7 .x6)) := by
      rw [h17]; try rfl
    have h18 := (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch
        (q17 s) (pcT17 _ _ p17))
    have f18 : fetch im (q17 s) = some (.base (.OR .x24 .x24 .x7)) := by
      rw [h18]; try rfl
    have s11 : ordinaryStep (q10 s) (.base (.SUB .x6 .x0 .x20)) = some (q11 s) := by
      rw [q11_eq]; first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have s12 : ordinaryStep (q11 s) (.base (.LD .x7 .x19 16#12)) = some (q12 s) :=
      (ld_ok (q11 s) _ _ _ _ (v6 ho) (by rw [sx16, x19_11])).trans (by rw [q12_eq])
    have s13 : ordinaryStep (q12 s) (.base (.SRL .x23 .x23 .x20)) = some (q13 s) := by
      rw [q13_eq]; first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have s14 : ordinaryStep (q13 s) (.base (.SLL .x8 .x24 .x6)) = some (q14 s) := by
      rw [q14_eq]; first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have s15 : ordinaryStep (q14 s) (.base (.OR .x23 .x23 .x8)) = some (q15 s) := by
      rw [q15_eq]; first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have s16 : ordinaryStep (q15 s) (.base (.SRL .x24 .x24 .x20)) = some (q16 s) := by
      rw [q16_eq]; first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have s17 : ordinaryStep (q16 s) (.base (.SLL .x7 .x7 .x6)) = some (q17 s) := by
      rw [q17_eq]; first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have s18 : ordinaryStep (q17 s) (.base (.OR .x24 .x24 .x7)) = some (q18 s) := by
      rw [q18_eq]; first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have post := Steps.step f11 s11 (.step f12 s12 (.step f13 s13 (.step f14 s14
      (.step f15 s15 (.step f16 s16 (.step f17 s17 (.step f18 s18 (.refl _))))))))
    refine ⟨_, _, q18 s, Steps.trans pre post, ?_, q18_x19, q18_x20, q18_x21, q18_x22, ?_, ?_,
      ?_, q18_mem s⟩
    · exact q18_pc_fall s pf
    · rw [if_neg ho]; exact q18_x23
    · rw [if_neg ho]; exact q18_x24
    · intro i h6 h7 h8 h19 h20 h21 h22 h23 h24
      exact q18_other i h6 h7 h8 h19 h20 h21 h22 h23 h24

#print axioms Alias29.U2752.ExtractRun.extractCode_image
#print axioms Alias29.U2752.ExtractRun.sx8
#print axioms Alias29.U2752.ExtractRun.sx16
#print axioms Alias29.U2752.ExtractRun.sx24
#print axioms Alias29.U2752.ExtractRun.sx0
#print axioms Alias29.U2752.ExtractRun.sx63
#print axioms Alias29.U2752.ExtractRun.sx80
#print axioms Alias29.U2752.ExtractRun.q1_eq
#print axioms Alias29.U2752.ExtractRun.q2_eq
#print axioms Alias29.U2752.ExtractRun.q3_eq
#print axioms Alias29.U2752.ExtractRun.q4_eq
#print axioms Alias29.U2752.ExtractRun.q5_eq
#print axioms Alias29.U2752.ExtractRun.q6_eq
#print axioms Alias29.U2752.ExtractRun.q7_eq
#print axioms Alias29.U2752.ExtractRun.q8_eq
#print axioms Alias29.U2752.ExtractRun.q9_eq
#print axioms Alias29.U2752.ExtractRun.q10_eq
#print axioms Alias29.U2752.ExtractRun.q11_eq
#print axioms Alias29.U2752.ExtractRun.q12_eq
#print axioms Alias29.U2752.ExtractRun.q13_eq
#print axioms Alias29.U2752.ExtractRun.q14_eq
#print axioms Alias29.U2752.ExtractRun.q15_eq
#print axioms Alias29.U2752.ExtractRun.q16_eq
#print axioms Alias29.U2752.ExtractRun.q17_eq
#print axioms Alias29.U2752.ExtractRun.q18_eq
#print axioms Alias29.U2752.ExtractRun.ex_ld
#print axioms Alias29.U2752.ExtractRun.ex_andi
#print axioms Alias29.U2752.ExtractRun.ex_srli
#print axioms Alias29.U2752.ExtractRun.ex_slli
#print axioms Alias29.U2752.ExtractRun.ex_addi
#print axioms Alias29.U2752.ExtractRun.ex_sub
#print axioms Alias29.U2752.ExtractRun.ex_srl
#print axioms Alias29.U2752.ExtractRun.ex_sll
#print axioms Alias29.U2752.ExtractRun.ex_or
#print axioms Alias29.U2752.ExtractRun.gs_eq
#print axioms Alias29.U2752.ExtractRun.gs_ne
#print axioms Alias29.U2752.ExtractRun.gs_mem
#print axioms Alias29.U2752.ExtractRun.gs_pc
#print axioms Alias29.U2752.ExtractRun.hx0
#print axioms Alias29.U2752.ExtractRun.ld_ok
#print axioms Alias29.U2752.ExtractRun.q10_reg
#print axioms Alias29.U2752.ExtractRun.q10_mem
#print axioms Alias29.U2752.ExtractRun.q9_pc
#print axioms Alias29.U2752.ExtractRun.q9_x19
#print axioms Alias29.U2752.ExtractRun.q9_x20
#print axioms Alias29.U2752.ExtractRun.q9_x21
#print axioms Alias29.U2752.ExtractRun.q9_x22
#print axioms Alias29.U2752.ExtractRun.q9_x23
#print axioms Alias29.U2752.ExtractRun.q9_x24
#print axioms Alias29.U2752.ExtractRun.q10_taken
#print axioms Alias29.U2752.ExtractRun.q10_fall
#print axioms Alias29.U2752.ExtractRun.q18_pc
#print axioms Alias29.U2752.ExtractRun.q18_pc_fall
#print axioms Alias29.U2752.ExtractRun.q18_x19
#print axioms Alias29.U2752.ExtractRun.q18_x20
#print axioms Alias29.U2752.ExtractRun.q18_x21
#print axioms Alias29.U2752.ExtractRun.q18_x22
#print axioms Alias29.U2752.ExtractRun.q18_x23
#print axioms Alias29.U2752.ExtractRun.q18_x24
#print axioms Alias29.U2752.ExtractRun.q18_mem
#print axioms Alias29.U2752.ExtractRun.q10_mem'
#print axioms Alias29.U2752.ExtractRun.q18_other
#print axioms Alias29.U2752.ExtractRun.q10_other
#print axioms Alias29.U2752.ExtractRun.pc_add4
#print axioms Alias29.U2752.ExtractRun.pcT10
#print axioms Alias29.U2752.ExtractRun.pcT11
#print axioms Alias29.U2752.ExtractRun.pcT12
#print axioms Alias29.U2752.ExtractRun.pcT13
#print axioms Alias29.U2752.ExtractRun.pcT14
#print axioms Alias29.U2752.ExtractRun.pcT15
#print axioms Alias29.U2752.ExtractRun.pcT16
#print axioms Alias29.U2752.ExtractRun.pcT17
#print axioms Alias29.U2752.ExtractRun.q11_x19
#print axioms Alias29.U2752.ExtractRun.q11_pc
#print axioms Alias29.U2752.ExtractRun.q12_pc
#print axioms Alias29.U2752.ExtractRun.q13_pc
#print axioms Alias29.U2752.ExtractRun.q14_pc
#print axioms Alias29.U2752.ExtractRun.q15_pc
#print axioms Alias29.U2752.ExtractRun.q16_pc
#print axioms Alias29.U2752.ExtractRun.q17_pc
#print axioms Alias29.U2752.ExtractRun.extract_run
end Alias29.U2752.ExtractRun
