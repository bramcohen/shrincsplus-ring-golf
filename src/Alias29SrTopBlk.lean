import Alias29SrTop
/- Adapted from 2756 Match search routines. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
section E1SrTopBlk

/-! # Tree search, part 6: straight-line blocks (`SrTopBlk.lean`) -/

namespace Alias29.Images.FieldTree.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open S
open Alias29.Images.Dp Alias29.Images.Startup
open Alias29.Images.Pk (allClob hashBufRange)
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree Alias29.Images.FieldTree Alias29.Images.Dp

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

abbrev bS (i n : Nat) : List (BitVec 32) := (CODE_ms_search.drop i).take n

abbrev kE.res := eval% srRes {} (bS 0 18) 18
theorem kE : symRun {} (bS 0 18) 0x1000#64 18 = some kE.res := rfl
abbrev kE2.res := eval% srRes {} (bS 18 6) 6
theorem kE2 : symRun {} (bS 18 6) 0x1000#64 6 = some kE2.res := rfl
abbrev kZ1.res := eval% srRes {} (bS 24 3) 9
theorem kZ1 : symRun {} (bS 24 3) 0x1000#64 9 = some kZ1.res := rfl
abbrev kZ2.res := eval% srRes {} (bS 27 2) 2
theorem kZ2 : symRun {} (bS 27 2) 0x1000#64 2 = some kZ2.res := rfl
abbrev kZ3.res := eval% srRes {} (bS 29 10) 19
theorem kZ3 : symRun {} (bS 29 10) 0x1000#64 19 = some kZ3.res := rfl
abbrev kL.res := eval% srRes {} (bS 39 3) 3
theorem kL : symRun {} (bS 39 3) 0x1000#64 3 = some kL.res := rfl
abbrev kF1.res := eval% srRes {} (bS 68 1) 1
theorem kF1 : symRun {} (bS 68 1) 0x1000#64 1 = some kF1.res := rfl
abbrev kF2.res := eval% srRes {} (bS 69 2) 2
theorem kF2 : symRun {} (bS 69 2) 0x1000#64 2 = some kF2.res := rfl
abbrev kV.res := eval% srRes {} (bS 71 1) 9
theorem kV : symRun {} (bS 71 1) 0x1000#64 9 = some kV.res := rfl
abbrev kV2.res := eval% srRes {} (bS 72 2) 2
theorem kV2 : symRun {} (bS 72 2) 0x1000#64 2 = some kV2.res := rfl
abbrev kR.res := eval% srRes {} (bS 74 3) 3
theorem kR : symRun {} (bS 74 3) 0x1000#64 3 = some kR.res := rfl
abbrev kR2.res := eval% srRes {} (bS 78 1) 9
theorem kR2 : symRun {} (bS 78 1) 0x1000#64 9 = some kR2.res := rfl
abbrev kN.res := eval% srRes {} (bS 79 3) 9
theorem kN : symRun {} (bS 79 3) 0x1000#64 9 = some kN.res := rfl
abbrev kP0.res := eval% srRes {} (bS 83 2) 2
theorem kP0 : symRun {} (bS 83 2) 0x1000#64 2 = some kP0.res := rfl
abbrev kPV.res := eval% srRes {} (bS 85 1) 9
theorem kPV : symRun {} (bS 85 1) 0x1000#64 9 = some kPV.res := rfl
abbrev kPV2.res := eval% srRes {} (bS 86 2) 2
theorem kPV2 : symRun {} (bS 86 2) 0x1000#64 2 = some kPV2.res := rfl
abbrev kP1.res := eval% srRes {} (bS 89 10) 10
theorem kP1 : symRun {} (bS 89 10) 0x1000#64 10 = some kP1.res := rfl
abbrev kP2.res := eval% srRes {} (bS 99 4) 9
theorem kP2 : symRun {} (bS 99 4) 0x1000#64 9 = some kP2.res := rfl
abbrev kP3.res := eval% srRes {} (bS 103 8) 8
theorem kP3 : symRun {} (bS 103 8) 0x1000#64 8 = some kP3.res := rfl
abbrev kPN.res := eval% srRes {} (bS 111 3) 9
theorem kPN : symRun {} (bS 111 3) 0x1000#64 9 = some kPN.res := rfl
abbrev kPE.res := eval% srRes {} (bS 114 2) 2
theorem kPE : symRun {} (bS 114 2) 0x1000#64 2 = some kPE.res := rfl
abbrev kS.res := eval% srRes {} (bS 117 1) 1
theorem kS : symRun {} (bS 117 1) 0x1000#64 1 = some kS.res := rfl
abbrev kD.res := eval% srRes {} (bS 118 1) 9
theorem kD : symRun {} (bS 118 1) 0x1000#64 9 = some kD.res := rfl
abbrev kD2.res := eval% srRes {} (bS 119 3) 3
theorem kD2 : symRun {} (bS 119 3) 0x1000#64 3 = some kD2.res := rfl
abbrev kM.res := eval% srRes {} (bS 304 3) 9
theorem kM : symRun {} (bS 304 3) 0x1000#64 9 = some kM.res := rfl
abbrev kM2.res := eval% srRes {} (bS 307 5) 9
theorem kM2 : symRun {} (bS 307 5) 0x1000#64 9 = some kM2.res := rfl
abbrev kQ0.res := eval% srRes {} (bS 313 7) 7
theorem kQ0 : symRun {} (bS 313 7) 0x1000#64 7 = some kQ0.res := rfl
abbrev kQ1.res := eval% srRes {} (bS 320 2) 9
theorem kQ1 : symRun {} (bS 320 2) 0x1000#64 9 = some kQ1.res := rfl
abbrev kQ2.res := eval% srRes {} (bS 322 2) 2
theorem kQ2 : symRun {} (bS 322 2) 0x1000#64 2 = some kQ2.res := rfl
abbrev kQ3.res := eval% srRes {} (bS 325 14) 14
theorem kQ3 : symRun {} (bS 325 14) 0x1000#64 14 = some kQ3.res := rfl
abbrev kQ4.res := eval% srRes {} (bS 339 3) 3
theorem kQ4 : symRun {} (bS 339 3) 0x1000#64 3 = some kQ4.res := rfl
abbrev kQ5.res := eval% srRes {} (bS 342 3) 9
theorem kQ5 : symRun {} (bS 342 3) 0x1000#64 9 = some kQ5.res := rfl
abbrev kQ6.res := eval% srRes {} (bS 345 1) 1
theorem kQ6 : symRun {} (bS 345 1) 0x1000#64 1 = some kQ6.res := rfl
abbrev kX.res := eval% srRes {} (bS 346 14) 14
theorem kX : symRun {} (bS 346 14) 0x1000#64 14 = some kX.res := rfl

variable {image : Image} {b : Word}

theorem tE (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 0) (h0 : Ok (s.getReg .x2 + 18446744073709551472#64)) (h1 : Ok (s.getReg .x2 + 18446744073709551480#64)) (h2 : Ok (s.getReg .x2 + 18446744073709551488#64)) (h3 : Ok (s.getReg .x2 + 18446744073709551496#64)) (h4 : Ok (s.getReg .x2 + 18446744073709551504#64)) (h5 : Ok (s.getReg .x2 + 18446744073709551512#64)) (h6 : Ok (s.getReg .x2 + 18446744073709551520#64)) (h7 : Ok (s.getReg .x2 + 18446744073709551528#64)) (h8 : Ok (s.getReg .x2 + 18446744073709551536#64)) (h9 : Ok (s.getReg .x2 + 18446744073709551544#64)) (h10 : Ok (s.getReg .x2 + 18446744073709551552#64)) (h11 : Ok (s.getReg .x2 + 18446744073709551560#64)) (h12 : Ok (s.getReg .x2 + 18446744073709551568#64)) (h13 : Ok (s.getReg .x2 + 18446744073709551576#64)) :
    ∃ t, Stp image b 18 18 [.x2, .x9, .x18, .x19] s t ∧
      t.getReg .x2 = s.getReg .x2 + 18446744073709551472#64 ∧
      t.getReg .x9 = s.getReg .x10 ∧
      t.getReg .x18 = s.getReg .x12 ∧
      t.getReg .x19 = s.getReg .x11 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 18446744073709551576#64 then s.getReg .x10 else if a = s.getReg .x2 + 18446744073709551568#64 then s.getReg .x27 else if a = s.getReg .x2 + 18446744073709551560#64 then s.getReg .x26 else if a = s.getReg .x2 + 18446744073709551552#64 then s.getReg .x25 else if a = s.getReg .x2 + 18446744073709551544#64 then s.getReg .x24 else if a = s.getReg .x2 + 18446744073709551536#64 then s.getReg .x23 else if a = s.getReg .x2 + 18446744073709551528#64 then s.getReg .x22 else if a = s.getReg .x2 + 18446744073709551520#64 then s.getReg .x21 else if a = s.getReg .x2 + 18446744073709551512#64 then s.getReg .x20 else if a = s.getReg .x2 + 18446744073709551504#64 then s.getReg .x19 else if a = s.getReg .x2 + 18446744073709551496#64 then s.getReg .x18 else if a = s.getReg .x2 + 18446744073709551488#64 then s.getReg .x9 else if a = s.getReg .x2 + 18446744073709551480#64 then s.getReg .x8 else if a = s.getReg .x2 + 18446744073709551472#64 then s.getReg .x1 else s.getMem a := by
  refine ⟨_, mkStp kE (subAt hc 0 18) hpc (by simp only [Result.obligs, kE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0⟩), rfl, rfl, rfl, rfl, fun a => by simp only [SymState.toState_getMem, kE.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩

theorem tE2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 18) (h0 : Ok (s.getReg .x10)) (h1 : Ok (s.getReg .x10 + 8#64)) (h2 : Ok (s.getReg .x10 + 16#64)) :
    ∃ t, Stp image b 6 24 [.x5, .x6, .x20, .x21, .x22, .x23] s t ∧
      t.getReg .x20 = s.getMem (s.getReg .x10) ∧
      t.getReg .x21 = s.getMem (s.getReg .x10 + 8#64) ∧
      t.getReg .x23 = s.getMem (s.getReg .x10 + 16#64) ∧
      t.getReg .x22 = 0x110000#64 ∧
      t.getReg .x5 = 0x110000#64 ∧
      t.getReg .x6 = 0x130000#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kE2 (subAt hc 18 6) hpc (by simp only [Result.obligs, kE2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1, h0⟩), rfl, rfl, rfl, rfl, rfl, rfl, memNil⟩

theorem tZ1 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 24) (h0 : Ok (s.getReg .x5)) :
    ∃ t, Stp image b 3 (if (s.getReg .x5 + 8#64).toNat < (s.getReg .x6).toNat then 24 else 27) [.x5] s t ∧
      t.getReg .x5 = s.getReg .x5 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 then 0#64 else s.getMem a := by
  refine ⟨_, mkStp kZ1 (subAt hc 24 3) hpc (by simp only [Result.obligs, kZ1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), rfl, fun a => by simp only [SymState.toState_getMem, kZ1.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩

theorem tZ2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 27) :
    ∃ t, Stp image b 2 29 [.x5, .x6] s t ∧
      t.getReg .x5 = 0x5b8000#64 ∧
      t.getReg .x6 = 0xdd3000#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kZ2 (subAt hc 27 2) hpc, rfl, rfl, memNil⟩

theorem tZ3 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 29) (h0 : Ok (s.getReg .x5)) (h1 : Ok (s.getReg .x5 + 8#64)) (h2 : Ok (s.getReg .x5 + 16#64)) (h3 : Ok (s.getReg .x5 + 24#64)) (h4 : Ok (s.getReg .x5 + 32#64)) (h5 : Ok (s.getReg .x5 + 40#64)) (h6 : Ok (s.getReg .x5 + 48#64)) (h7 : Ok (s.getReg .x5 + 56#64)) :
    ∃ t, Stp image b 10 (if (s.getReg .x5 + 64#64).toNat < (s.getReg .x6).toNat then 29 else 39) [.x5] s t ∧
      t.getReg .x5 = s.getReg .x5 + 64#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 + 56#64 then 0#64 else if a = s.getReg .x5 + 48#64 then 0#64 else if a = s.getReg .x5 + 40#64 then 0#64 else if a = s.getReg .x5 + 32#64 then 0#64 else if a = s.getReg .x5 + 24#64 then 0#64 else if a = s.getReg .x5 + 16#64 then 0#64 else if a = s.getReg .x5 + 8#64 then 0#64 else if a = s.getReg .x5 then 0#64 else s.getMem a := by
  refine ⟨_, mkStp kZ3 (subAt hc 29 10) hpc (by simp only [Result.obligs, kZ3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h7, h6, h5, h4, h3, h2, h1, h0⟩), rfl, fun a => by simp only [SymState.toState_getMem, kZ3.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩

theorem tL (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 39) :
    ∃ t, Stp image b 3 48 [.x8, .x24] s t ∧
      t.getReg .x8 = 1#64 ∧
      t.getReg .x24 = s.getReg .x22 + 32#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kL (subAt hc 39 3) hpc, rfl, rfl, memNil⟩

/-- Word 67 is a detour (`SrGo`); 68 and 69 are also entries of the joint search, as are 83, 117 and 313. -/
theorem tF1 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 68) (h0 : Ok (s.getReg .x19 + 120#64)) :
    ∃ t, Stp image b 1 69 [] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + 120#64 then s.getReg .x11 else s.getMem a := by
  refine ⟨_, mkStp kF1 (subAt hc 68 1) hpc (by simp only [Result.obligs, kF1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), fun a => by simp only [SymState.toState_getMem, kF1.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩

theorem tF2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 69) :
    ∃ t, Stp image b 2 71 [.x8, .x27] s t ∧
      t.getReg .x8 = 2#64 ∧
      t.getReg .x27 = 2#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kF2 (subAt hc 69 2) hpc, rfl, rfl, memNil⟩

theorem tV (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 71) :
    ∃ t, Stp image b 1 (if s.getReg .x8 = s.getReg .x27 then 72 else 74) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kV (subAt hc 71 1) hpc, memNil⟩

theorem tV2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 72) :
    ∃ t, Stp image b 2 74 [.x9, .x27] s t ∧
      t.getReg .x27 = s.getReg .x27 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kV2 (subAt hc 72 2) hpc, rfl, rfl, memNil⟩

theorem tR (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 74) (h0 : Ok (s.getReg .x22 + s.getReg .x8 <<< 5)) :
    ∃ t, Stp image b 3 77 [.x5, .x25] s t ∧
      t.getReg .x25 = s.getMem (s.getReg .x22 + s.getReg .x8 <<< 5) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kR (subAt hc 74 3) hpc (by simp only [Result.obligs, kR.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), rfl, memNil⟩

theorem tR2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 78) :
    ∃ t, Stp image b 1 (if s.getReg .x17 = 0#64 then 79 else 116) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kR2 (subAt hc 78 1) hpc, memNil⟩

theorem tN (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 79) :
    ∃ t, Stp image b 3 (if (s.getReg .x8 + 1#64).toNat < (s.getReg .x20 <<< 1).toNat then 71 else 82) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kN (subAt hc 79 3) hpc, rfl, memNil⟩

theorem tP0 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 83) :
    ∃ t, Stp image b 2 85 [.x8, .x27] s t ∧
      t.getReg .x8 = 2#64 ∧
      t.getReg .x27 = 2#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kP0 (subAt hc 83 2) hpc, rfl, rfl, memNil⟩

theorem tPV (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 85) :
    ∃ t, Stp image b 1 (if s.getReg .x8 = s.getReg .x27 then 86 else 88) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kPV (subAt hc 85 1) hpc, memNil⟩

theorem tPV2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 86) :
    ∃ t, Stp image b 2 88 [.x9, .x27] s t ∧
      t.getReg .x27 = s.getReg .x27 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kPV2 (subAt hc 86 2) hpc, rfl, rfl, memNil⟩

theorem tP1 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 89) (h0 : Ok ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) (h1 : Ok ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3))) (h2 : Ok ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 8#64)) (h3 : Ok ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 16#64)) :
    ∃ t, Stp image b 10 99 [.x5, .x7, .x14, .x15, .x16, .x28, .x31] s t ∧
      t.getReg .x31 = (s.getReg .x19 + s.getReg .x8 <<< 5) ∧
      t.getReg .x14 = s.getMem (s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) ∧
      t.getReg .x15 = s.getMem ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 8#64) ∧
      t.getReg .x16 = s.getMem ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 16#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kP1 (subAt hc 89 10) hpc (by simp only [Result.obligs, kP1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h3, h2, h1, h0⟩), rfl, rfl, rfl, rfl, memNil⟩

theorem tP2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 99) (h0 : Ok (s.getReg .x31)) (h1 : Ok (s.getReg .x31 + 8#64)) (h2 : Ok (s.getReg .x31 + 16#64)) :
    ∃ t, Stp image b 4 (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 103 else 111) [] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x31 + 16#64 then 0#64 else if a = s.getReg .x31 + 8#64 then s.getReg .x15 else if a = s.getReg .x31 then s.getReg .x14 else s.getMem a := by
  refine ⟨_, mkStp kP2 (subAt hc 99 4) hpc (by simp only [Result.obligs, kP2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1, h0⟩), fun a => by simp only [SymState.toState_getMem, kP2.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩

theorem tP3 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 103) (h0 : Ok (s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64)) (h1 : Ok (s.getReg .x19 + s.getReg .x8 <<< 6 + 56#64)) :
    ∃ t, Stp image b 8 111 [.x5, .x6] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + s.getReg .x8 <<< 6 + 56#64 then (s.getReg .x16 <<< 32) >>> 48 else if a = s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64 then (s.getReg .x16 <<< 48) >>> 48 else s.getMem a := by
  refine ⟨_, mkStp kP3 (subAt hc 103 8) hpc (by simp only [Result.obligs, kP3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h1, h0⟩), fun a => by simp only [SymState.toState_getMem, kP3.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩

theorem tPN (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 111) :
    ∃ t, Stp image b 3 (if (s.getReg .x8 + 1#64).toNat < (s.getReg .x20 <<< 1).toNat then 85 else 114) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kPN (subAt hc 111 3) hpc, rfl, memNil⟩

theorem tPE (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 114) :
    ∃ t, Stp image b 2 346 [.x10] s t ∧
      t.getReg .x10 = 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kPE (subAt hc 114 2) hpc, rfl, memNil⟩

theorem tS (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 117) :
    ∃ t, Stp image b 1 118 [.x8] s t ∧
      t.getReg .x8 = 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kS (subAt hc 117 1) hpc, rfl, memNil⟩

theorem tD (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 118) :
    ∃ t, Stp image b 1 (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 119 else 122) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kD (subAt hc 118 1) hpc, memNil⟩

theorem tD2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 119) :
    ∃ t, Stp image b 3 118 [.x8, .x9] s t ∧
      t.getReg .x8 = s.getReg .x8 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kD2 (subAt hc 119 3) hpc, rfl, rfl, memNil⟩

theorem tM (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 304) :
    ∃ t, Stp image b 3 (if s.getReg .x8 &&& 1#64 = 0#64 then 118 else 307) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kM (subAt hc 304 3) hpc, rfl, memNil⟩

theorem tM2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 307) :
    ∃ t, Stp image b 5 (if (s.getReg .x8 + 18446744073709551615#64) >>> 1 = 1#64 then 312 else 137) [.x5, .x8, .x9] s t ∧
      t.getReg .x8 = (s.getReg .x8 + 18446744073709551615#64) >>> 1 ∧
      t.getReg .x9 = s.getReg .x9 + 18446744073709551552#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kM2 (subAt hc 307 5) hpc, rfl, rfl, memNil⟩

theorem tQ0 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 313) (h1 : Ok (s.getReg .x9 + 120#64)) (h2 : Ok (BinOp.sll.eval (s.getReg .x8 <<< 1) (s.getReg .x6) + s.getMem (s.getReg .x9 + 120#64))) :
    ∃ t, Stp image b 7 320 [.x5, .x6, .x27] s t ∧
      t.getReg .x27 = (s.getMem (BinOp.sll.eval (s.getReg .x8 <<< 1) (s.getReg .x6) + s.getMem (s.getReg .x9 + 120#64)) <<< 32) >>> 32 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kQ0 (subAt hc 313 7) hpc (by simp only [Result.obligs, kQ0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), rfl, memNil⟩

theorem tQ1 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 320) :
    ∃ t, Stp image b 2 (if s.getReg .x27 = 0#64 then 346 else 322) [.x10] s t ∧
      t.getReg .x10 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kQ1 (subAt hc 320 2) hpc, rfl, memNil⟩

theorem tQ2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 322) :
    ∃ t, Stp image b 2 324 [.x10, .x11] s t ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kQ2 (subAt hc 322 2) hpc, rfl, rfl, memNil⟩

theorem tQ3 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 325) (h0 : Ok (s.getReg .x10)) (h1 : Ok (s.getReg .x9 + 88#64)) (h2 : Ok (s.getReg .x9 + 104#64)) (h3 : Ok (s.getReg .x9 + 120#64)) (h4 : Ok ((BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3))) :
    ∃ t, Stp image b 14 339 [.x5, .x6, .x11, .x30, .x31] s t ∧
      t.getReg .x5 = (s.getMem (BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3) <<< 32) >>> 32 ∧
      t.getReg .x11 = (s.getMem (BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3) <<< 32) >>> 32 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kQ3 (subAt hc 325 14) hpc (by simp only [Result.obligs, kQ3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h4, h3, h2, h1, h0⟩), rfl, rfl, memNil⟩

theorem tQ4 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 339) (h0 : Ok (s.getReg .x19 + 120#64)) (h1 : Ok (s.getReg .x19 + 88#64)) :
    ∃ t, Stp image b 3 342 [.x6] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + 88#64 then s.getReg .x27 + 18446744073709551615#64 else if a = s.getReg .x19 + 120#64 then s.getReg .x11 else s.getMem a := by
  refine ⟨_, mkStp kQ4 (subAt hc 339 3) hpc (by simp only [Result.obligs, kQ4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h1, h0⟩), fun a => by simp only [SymState.toState_getMem, kQ4.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩

theorem tQ5 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 342) (h0 : Ok (s.getReg .x10 + 16#64)) :
    ∃ t, Stp image b 3 (if s.getReg .x5 = 0#64 then 320 else 345) [.x27] s t ∧
      t.getReg .x27 = s.getMem (s.getReg .x10 + 16#64) >>> 48 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kQ5 (subAt hc 342 3) hpc (by simp only [Result.obligs, kQ5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), rfl, memNil⟩

theorem tQ6 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 345) :
    ∃ t, Stp image b 1 82 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kQ6 (subAt hc 345 1) hpc, memNil⟩

theorem tX (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 346) (h0 : Ok (s.getReg .x2)) (h1 : Ok (s.getReg .x2 + 8#64)) (h2 : Ok (s.getReg .x2 + 16#64)) (h3 : Ok (s.getReg .x2 + 24#64)) (h4 : Ok (s.getReg .x2 + 32#64)) (h5 : Ok (s.getReg .x2 + 40#64)) (h6 : Ok (s.getReg .x2 + 48#64)) (h7 : Ok (s.getReg .x2 + 56#64)) (h8 : Ok (s.getReg .x2 + 64#64)) (h9 : Ok (s.getReg .x2 + 72#64)) (h10 : Ok (s.getReg .x2 + 80#64)) (h11 : Ok (s.getReg .x2 + 88#64)) (h12 : Ok (s.getReg .x2 + 96#64)) :
    ∃ t, Stp image b 14 360 [.x2, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] s t ∧
      t.getReg .x1 = s.getMem (s.getReg .x2) ∧
      t.getReg .x8 = s.getMem (s.getReg .x2 + 8#64) ∧
      t.getReg .x9 = s.getMem (s.getReg .x2 + 16#64) ∧
      t.getReg .x18 = s.getMem (s.getReg .x2 + 24#64) ∧
      t.getReg .x19 = s.getMem (s.getReg .x2 + 32#64) ∧
      t.getReg .x20 = s.getMem (s.getReg .x2 + 40#64) ∧
      t.getReg .x21 = s.getMem (s.getReg .x2 + 48#64) ∧
      t.getReg .x22 = s.getMem (s.getReg .x2 + 56#64) ∧
      t.getReg .x23 = s.getMem (s.getReg .x2 + 64#64) ∧
      t.getReg .x24 = s.getMem (s.getReg .x2 + 72#64) ∧
      t.getReg .x25 = s.getMem (s.getReg .x2 + 80#64) ∧
      t.getReg .x26 = s.getMem (s.getReg .x2 + 88#64) ∧
      t.getReg .x27 = s.getMem (s.getReg .x2 + 96#64) ∧
      t.getReg .x2 = s.getReg .x2 + 144#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp kX (subAt hc 346 14) hpc (by simp only [Result.obligs, kX.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0⟩), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, memNil⟩

end Alias29.Images.FieldTree.Sr.Top

end E1SrTopBlk

