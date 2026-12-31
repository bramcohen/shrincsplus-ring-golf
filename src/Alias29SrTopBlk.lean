import Alias29SrTop
/- Adapted from 2756 Match search routines. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
section E1SrTopBlk

/-! # Tree search, part 6: straight-line blocks (`SrTopBlk.lean`) -/

namespace Alias29.Images.FieldTree.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.Dp Alias29.Images.Startup
open Alias29.Images.Pk (allClob hashBufRange)
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree Alias29.Images.FieldTree Alias29.Images.Dp

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

abbrev bS (i n : Nat) : List (BitVec 32) := (CODE_ms_search.drop i).take n

abbrev kE.res : Result := eval% ((symRun {} (bS 0 18) 0x1000#64 18).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kE : (symRun {} (bS 0 18) 0x1000#64 18) = some kE.res := Eq.refl (some kE.res)
#print axioms kE
abbrev kE2.res : Result := eval% ((symRun {} (bS 18 6) 0x1000#64 6).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kE2 : (symRun {} (bS 18 6) 0x1000#64 6) = some kE2.res := Eq.refl (some kE2.res)
#print axioms kE2
abbrev kZ1.res : Result := eval% ((symRun {} (bS 24 3) 0x1000#64 9).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kZ1 : (symRun {} (bS 24 3) 0x1000#64 9) = some kZ1.res := Eq.refl (some kZ1.res)
#print axioms kZ1
abbrev kZ2.res : Result := eval% ((symRun {} (bS 27 2) 0x1000#64 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kZ2 : (symRun {} (bS 27 2) 0x1000#64 2) = some kZ2.res := Eq.refl (some kZ2.res)
#print axioms kZ2
abbrev kZ3.res : Result := eval% ((symRun {} (bS 29 10) 0x1000#64 19).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kZ3 : (symRun {} (bS 29 10) 0x1000#64 19) = some kZ3.res := Eq.refl (some kZ3.res)
#print axioms kZ3
abbrev kL.res : Result := eval% ((symRun {} (bS 39 3) 0x1000#64 3).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kL : (symRun {} (bS 39 3) 0x1000#64 3) = some kL.res := Eq.refl (some kL.res)
#print axioms kL
abbrev kF1.res : Result := eval% ((symRun {} (bS 68 1) 0x1000#64 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kF1 : (symRun {} (bS 68 1) 0x1000#64 1) = some kF1.res := Eq.refl (some kF1.res)
#print axioms kF1
abbrev kF2.res : Result := eval% ((symRun {} (bS 69 2) 0x1000#64 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kF2 : (symRun {} (bS 69 2) 0x1000#64 2) = some kF2.res := Eq.refl (some kF2.res)
#print axioms kF2
abbrev kV.res : Result := eval% ((symRun {} (bS 71 1) 0x1000#64 9).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kV : (symRun {} (bS 71 1) 0x1000#64 9) = some kV.res := Eq.refl (some kV.res)
#print axioms kV
abbrev kV2.res : Result := eval% ((symRun {} (bS 72 2) 0x1000#64 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kV2 : (symRun {} (bS 72 2) 0x1000#64 2) = some kV2.res := Eq.refl (some kV2.res)
#print axioms kV2
abbrev kR.res : Result := eval% ((symRun {} (bS 74 3) 0x1000#64 3).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kR : (symRun {} (bS 74 3) 0x1000#64 3) = some kR.res := Eq.refl (some kR.res)
#print axioms kR
abbrev kR2.res : Result := eval% ((symRun {} (bS 78 1) 0x1000#64 9).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kR2 : (symRun {} (bS 78 1) 0x1000#64 9) = some kR2.res := Eq.refl (some kR2.res)
#print axioms kR2
abbrev kN.res : Result := eval% ((symRun {} (bS 79 3) 0x1000#64 9).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kN : (symRun {} (bS 79 3) 0x1000#64 9) = some kN.res := Eq.refl (some kN.res)
#print axioms kN
abbrev kP0.res : Result := eval% ((symRun {} (bS 83 2) 0x1000#64 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kP0 : (symRun {} (bS 83 2) 0x1000#64 2) = some kP0.res := Eq.refl (some kP0.res)
#print axioms kP0
abbrev kPV.res : Result := eval% ((symRun {} (bS 85 1) 0x1000#64 9).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kPV : (symRun {} (bS 85 1) 0x1000#64 9) = some kPV.res := Eq.refl (some kPV.res)
#print axioms kPV
abbrev kPV2.res : Result := eval% ((symRun {} (bS 86 2) 0x1000#64 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kPV2 : (symRun {} (bS 86 2) 0x1000#64 2) = some kPV2.res := Eq.refl (some kPV2.res)
#print axioms kPV2
abbrev kP1.res : Result := eval% ((symRun {} (bS 89 10) 0x1000#64 10).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kP1 : (symRun {} (bS 89 10) 0x1000#64 10) = some kP1.res := Eq.refl (some kP1.res)
#print axioms kP1
abbrev kP2.res : Result := eval% ((symRun {} (bS 99 4) 0x1000#64 9).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kP2 : (symRun {} (bS 99 4) 0x1000#64 9) = some kP2.res := Eq.refl (some kP2.res)
#print axioms kP2
abbrev kP3.res : Result := eval% ((symRun {} (bS 103 8) 0x1000#64 8).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kP3 : (symRun {} (bS 103 8) 0x1000#64 8) = some kP3.res := Eq.refl (some kP3.res)
#print axioms kP3
abbrev kPN.res : Result := eval% ((symRun {} (bS 111 3) 0x1000#64 9).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kPN : (symRun {} (bS 111 3) 0x1000#64 9) = some kPN.res := Eq.refl (some kPN.res)
#print axioms kPN
abbrev kPE.res : Result := eval% ((symRun {} (bS 114 2) 0x1000#64 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kPE : (symRun {} (bS 114 2) 0x1000#64 2) = some kPE.res := Eq.refl (some kPE.res)
#print axioms kPE
abbrev kS.res : Result := eval% ((symRun {} (bS 117 1) 0x1000#64 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kS : (symRun {} (bS 117 1) 0x1000#64 1) = some kS.res := Eq.refl (some kS.res)
#print axioms kS
abbrev kD.res : Result := eval% ((symRun {} (bS 118 1) 0x1000#64 9).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kD : (symRun {} (bS 118 1) 0x1000#64 9) = some kD.res := Eq.refl (some kD.res)
#print axioms kD
abbrev kD2.res : Result := eval% ((symRun {} (bS 119 3) 0x1000#64 3).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kD2 : (symRun {} (bS 119 3) 0x1000#64 3) = some kD2.res := Eq.refl (some kD2.res)
#print axioms kD2
abbrev kM.res : Result := eval% ((symRun {} (bS 304 3) 0x1000#64 9).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kM : (symRun {} (bS 304 3) 0x1000#64 9) = some kM.res := Eq.refl (some kM.res)
#print axioms kM
abbrev kM2.res : Result := eval% ((symRun {} (bS 307 5) 0x1000#64 9).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kM2 : (symRun {} (bS 307 5) 0x1000#64 9) = some kM2.res := Eq.refl (some kM2.res)
#print axioms kM2
abbrev kQ0.res : Result := eval% ((symRun {} (bS 313 7) 0x1000#64 7).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kQ0 : (symRun {} (bS 313 7) 0x1000#64 7) = some kQ0.res := Eq.refl (some kQ0.res)
#print axioms kQ0
abbrev kQ1.res : Result := eval% ((symRun {} (bS 320 2) 0x1000#64 9).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kQ1 : (symRun {} (bS 320 2) 0x1000#64 9) = some kQ1.res := Eq.refl (some kQ1.res)
#print axioms kQ1
abbrev kQ2.res : Result := eval% ((symRun {} (bS 322 2) 0x1000#64 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kQ2 : (symRun {} (bS 322 2) 0x1000#64 2) = some kQ2.res := Eq.refl (some kQ2.res)
#print axioms kQ2
abbrev kQ3.res : Result := eval% ((symRun {} (bS 325 14) 0x1000#64 14).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kQ3 : (symRun {} (bS 325 14) 0x1000#64 14) = some kQ3.res := Eq.refl (some kQ3.res)
#print axioms kQ3
abbrev kQ4.res : Result := eval% ((symRun {} (bS 339 3) 0x1000#64 3).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kQ4 : (symRun {} (bS 339 3) 0x1000#64 3) = some kQ4.res := Eq.refl (some kQ4.res)
#print axioms kQ4
abbrev kQ5.res : Result := eval% ((symRun {} (bS 342 3) 0x1000#64 9).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kQ5 : (symRun {} (bS 342 3) 0x1000#64 9) = some kQ5.res := Eq.refl (some kQ5.res)
#print axioms kQ5
abbrev kQ6.res : Result := eval% ((symRun {} (bS 345 1) 0x1000#64 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kQ6 : (symRun {} (bS 345 1) 0x1000#64 1) = some kQ6.res := Eq.refl (some kQ6.res)
#print axioms kQ6
abbrev kX.res : Result := eval% ((symRun {} (bS 346 14) 0x1000#64 14).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kX : (symRun {} (bS 346 14) 0x1000#64 14) = some kX.res := Eq.refl (some kX.res)
#print axioms kX

variable {image : Image} {b : Word}

theorem tE (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 0) (h0 : Ok (s.getReg .x2 + 18446744073709551472#64)) (h1 : Ok (s.getReg .x2 + 18446744073709551480#64)) (h2 : Ok (s.getReg .x2 + 18446744073709551488#64)) (h3 : Ok (s.getReg .x2 + 18446744073709551496#64)) (h4 : Ok (s.getReg .x2 + 18446744073709551504#64)) (h5 : Ok (s.getReg .x2 + 18446744073709551512#64)) (h6 : Ok (s.getReg .x2 + 18446744073709551520#64)) (h7 : Ok (s.getReg .x2 + 18446744073709551528#64)) (h8 : Ok (s.getReg .x2 + 18446744073709551536#64)) (h9 : Ok (s.getReg .x2 + 18446744073709551544#64)) (h10 : Ok (s.getReg .x2 + 18446744073709551552#64)) (h11 : Ok (s.getReg .x2 + 18446744073709551560#64)) (h12 : Ok (s.getReg .x2 + 18446744073709551568#64)) (h13 : Ok (s.getReg .x2 + 18446744073709551576#64)) :
    ∃ t, Stp image b 18 18 [.x2, .x9, .x18, .x19] s t ∧
      t.getReg .x2 = s.getReg .x2 + 18446744073709551472#64 ∧
      t.getReg .x9 = s.getReg .x10 ∧
      t.getReg .x18 = s.getReg .x12 ∧
      t.getReg .x19 = s.getReg .x11 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 18446744073709551576#64 then s.getReg .x10 else if a = s.getReg .x2 + 18446744073709551568#64 then s.getReg .x27 else if a = s.getReg .x2 + 18446744073709551560#64 then s.getReg .x26 else if a = s.getReg .x2 + 18446744073709551552#64 then s.getReg .x25 else if a = s.getReg .x2 + 18446744073709551544#64 then s.getReg .x24 else if a = s.getReg .x2 + 18446744073709551536#64 then s.getReg .x23 else if a = s.getReg .x2 + 18446744073709551528#64 then s.getReg .x22 else if a = s.getReg .x2 + 18446744073709551520#64 then s.getReg .x21 else if a = s.getReg .x2 + 18446744073709551512#64 then s.getReg .x20 else if a = s.getReg .x2 + 18446744073709551504#64 then s.getReg .x19 else if a = s.getReg .x2 + 18446744073709551496#64 then s.getReg .x18 else if a = s.getReg .x2 + 18446744073709551488#64 then s.getReg .x9 else if a = s.getReg .x2 + 18446744073709551480#64 then s.getReg .x8 else if a = s.getReg .x2 + 18446744073709551472#64 then s.getReg .x1 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kE rfl (CodeAt.sub hc 0 18 (by decide)) s hpc (by simp only [Result.obligs, kE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), fun a => by simp only [SymState.toState_getMem, kE.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kE.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tE2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 18) (h0 : Ok (s.getReg .x10)) (h1 : Ok (s.getReg .x10 + 8#64)) (h2 : Ok (s.getReg .x10 + 16#64)) :
    ∃ t, Stp image b 6 24 [.x5, .x6, .x20, .x21, .x22, .x23] s t ∧
      t.getReg .x20 = s.getMem (s.getReg .x10) ∧
      t.getReg .x21 = s.getMem (s.getReg .x10 + 8#64) ∧
      t.getReg .x23 = s.getMem (s.getReg .x10 + 16#64) ∧
      t.getReg .x22 = 0x110000#64 ∧
      t.getReg .x5 = 0x110000#64 ∧
      t.getReg .x6 = 0x130000#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kE2 rfl (CodeAt.sub hc 18 6 (by decide)) s hpc (by simp only [Result.obligs, kE2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kE2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tZ1 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 24) (h0 : Ok (s.getReg .x5)) :
    ∃ t, Stp image b 3 (if (s.getReg .x5 + 8#64).toNat < (s.getReg .x6).toNat then 24 else 27) [.x5] s t ∧
      t.getReg .x5 = s.getReg .x5 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 then 0#64 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kZ1 rfl (CodeAt.sub hc 24 3 (by decide)) s hpc (by simp only [Result.obligs, kZ1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, kZ1.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kZ1.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tZ2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 27) :
    ∃ t, Stp image b 2 29 [.x5, .x6] s t ∧
      t.getReg .x5 = 0x5b8000#64 ∧
      t.getReg .x6 = 0xdd3000#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kZ2 rfl (CodeAt.sub hc 27 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kZ2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tZ3 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 29) (h0 : Ok (s.getReg .x5)) (h1 : Ok (s.getReg .x5 + 8#64)) (h2 : Ok (s.getReg .x5 + 16#64)) (h3 : Ok (s.getReg .x5 + 24#64)) (h4 : Ok (s.getReg .x5 + 32#64)) (h5 : Ok (s.getReg .x5 + 40#64)) (h6 : Ok (s.getReg .x5 + 48#64)) (h7 : Ok (s.getReg .x5 + 56#64)) :
    ∃ t, Stp image b 10 (if (s.getReg .x5 + 64#64).toNat < (s.getReg .x6).toNat then 29 else 39) [.x5] s t ∧
      t.getReg .x5 = s.getReg .x5 + 64#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 + 56#64 then 0#64 else if a = s.getReg .x5 + 48#64 then 0#64 else if a = s.getReg .x5 + 40#64 then 0#64 else if a = s.getReg .x5 + 32#64 then 0#64 else if a = s.getReg .x5 + 24#64 then 0#64 else if a = s.getReg .x5 + 16#64 then 0#64 else if a = s.getReg .x5 + 8#64 then 0#64 else if a = s.getReg .x5 then 0#64 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kZ3 rfl (CodeAt.sub hc 29 10 (by decide)) s hpc (by simp only [Result.obligs, kZ3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h7, h6, h5, h4, h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, kZ3.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kZ3.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tL (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 39) :
    ∃ t, Stp image b 3 48 [.x8, .x24] s t ∧
      t.getReg .x8 = 1#64 ∧
      t.getReg .x24 = s.getReg .x22 + 32#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kL rfl (CodeAt.sub hc 39 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kL.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

/-- Word 67 is a detour (`SrGo`); 68 and 69 are also entries of the joint search, as are 83, 117 and 313. -/
theorem tF1 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 68) (h0 : Ok (s.getReg .x19 + 120#64)) :
    ∃ t, Stp image b 1 69 [] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + 120#64 then s.getReg .x11 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kF1 rfl (CodeAt.sub hc 68 1 (by decide)) s hpc (by simp only [Result.obligs, kF1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kF1.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kF1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tF2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 69) :
    ∃ t, Stp image b 2 71 [.x8, .x27] s t ∧
      t.getReg .x8 = 2#64 ∧
      t.getReg .x27 = 2#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kF2 rfl (CodeAt.sub hc 69 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kF2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tV (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 71) :
    ∃ t, Stp image b 1 (if s.getReg .x8 = s.getReg .x27 then 72 else 74) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kV rfl (CodeAt.sub hc 71 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kV.res, E.eval]; exact pcF (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tV2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 72) :
    ∃ t, Stp image b 2 74 [.x9, .x27] s t ∧
      t.getReg .x27 = s.getReg .x27 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kV2 rfl (CodeAt.sub hc 72 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kV2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tR (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 74) (h0 : Ok (s.getReg .x22 + s.getReg .x8 <<< 5)) :
    ∃ t, Stp image b 3 77 [.x5, .x25] s t ∧
      t.getReg .x25 = s.getMem (s.getReg .x22 + s.getReg .x8 <<< 5) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kR rfl (CodeAt.sub hc 74 3 (by decide)) s hpc (by simp only [Result.obligs, kR.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kR.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tR2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 78) :
    ∃ t, Stp image b 1 (if s.getReg .x17 = 0#64 then 79 else 116) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kR2 rfl (CodeAt.sub hc 78 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kR2.res, E.eval]; exact pcF (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tN (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 79) :
    ∃ t, Stp image b 3 (if (s.getReg .x8 + 1#64).toNat < (s.getReg .x20 <<< 1).toNat then 71 else 82) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kN rfl (CodeAt.sub hc 79 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kN.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tP0 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 83) :
    ∃ t, Stp image b 2 85 [.x8, .x27] s t ∧
      t.getReg .x8 = 2#64 ∧
      t.getReg .x27 = 2#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kP0 rfl (CodeAt.sub hc 83 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kP0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tPV (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 85) :
    ∃ t, Stp image b 1 (if s.getReg .x8 = s.getReg .x27 then 86 else 88) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kPV rfl (CodeAt.sub hc 85 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPV.res, E.eval]; exact pcF (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tPV2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 86) :
    ∃ t, Stp image b 2 88 [.x9, .x27] s t ∧
      t.getReg .x27 = s.getReg .x27 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kPV2 rfl (CodeAt.sub hc 86 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPV2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tP1 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 89) (h0 : Ok ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) (h1 : Ok ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3))) (h2 : Ok ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 8#64)) (h3 : Ok ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 16#64)) :
    ∃ t, Stp image b 10 99 [.x5, .x7, .x14, .x15, .x16, .x28, .x31] s t ∧
      t.getReg .x31 = (s.getReg .x19 + s.getReg .x8 <<< 5) ∧
      t.getReg .x14 = s.getMem (s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) ∧
      t.getReg .x15 = s.getMem ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 8#64) ∧
      t.getReg .x16 = s.getMem ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 16#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kP1 rfl (CodeAt.sub hc 89 10 (by decide)) s hpc (by simp only [Result.obligs, kP1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kP1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tP2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 99) (h0 : Ok (s.getReg .x31)) (h1 : Ok (s.getReg .x31 + 8#64)) (h2 : Ok (s.getReg .x31 + 16#64)) :
    ∃ t, Stp image b 4 (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 103 else 111) [] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x31 + 16#64 then 0#64 else if a = s.getReg .x31 + 8#64 then s.getReg .x15 else if a = s.getReg .x31 then s.getReg .x14 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kP2 rfl (CodeAt.sub hc 99 4 (by decide)) s hpc (by simp only [Result.obligs, kP2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kP2.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kP2.res, E.eval]; exact pcF (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tP3 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 103) (h0 : Ok (s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64)) (h1 : Ok (s.getReg .x19 + s.getReg .x8 <<< 6 + 56#64)) :
    ∃ t, Stp image b 8 111 [.x5, .x6] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + s.getReg .x8 <<< 6 + 56#64 then (s.getReg .x16 <<< 32) >>> 48 else if a = s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64 then (s.getReg .x16 <<< 48) >>> 48 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kP3 rfl (CodeAt.sub hc 103 8 (by decide)) s hpc (by simp only [Result.obligs, kP3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kP3.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kP3.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tPN (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 111) :
    ∃ t, Stp image b 3 (if (s.getReg .x8 + 1#64).toNat < (s.getReg .x20 <<< 1).toNat then 85 else 114) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kPN rfl (CodeAt.sub hc 111 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPN.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tPE (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 114) :
    ∃ t, Stp image b 2 346 [.x10] s t ∧
      t.getReg .x10 = 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kPE rfl (CodeAt.sub hc 114 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPE.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tS (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 117) :
    ∃ t, Stp image b 1 118 [.x8] s t ∧
      t.getReg .x8 = 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kS rfl (CodeAt.sub hc 117 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kS.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tD (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 118) :
    ∃ t, Stp image b 1 (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 119 else 122) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kD rfl (CodeAt.sub hc 118 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kD.res, E.eval]; exact pcF (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tD2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 119) :
    ∃ t, Stp image b 3 118 [.x8, .x9] s t ∧
      t.getReg .x8 = s.getReg .x8 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kD2 rfl (CodeAt.sub hc 119 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kD2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tM (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 304) :
    ∃ t, Stp image b 3 (if s.getReg .x8 &&& 1#64 = 0#64 then 118 else 307) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kM rfl (CodeAt.sub hc 304 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kM.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tM2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 307) :
    ∃ t, Stp image b 5 (if (s.getReg .x8 + 18446744073709551615#64) >>> 1 = 1#64 then 312 else 137) [.x5, .x8, .x9] s t ∧
      t.getReg .x8 = (s.getReg .x8 + 18446744073709551615#64) >>> 1 ∧
      t.getReg .x9 = s.getReg .x9 + 18446744073709551552#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kM2 rfl (CodeAt.sub hc 307 5 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kM2.res, E.eval]; exact pcF (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tQ0 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 313) (h1 : Ok (s.getReg .x9 + 120#64)) (h2 : Ok (BinOp.sll.eval (s.getReg .x8 <<< 1) (s.getReg .x6) + s.getMem (s.getReg .x9 + 120#64))) :
    ∃ t, Stp image b 7 320 [.x5, .x6, .x27] s t ∧
      t.getReg .x27 = (s.getMem (BinOp.sll.eval (s.getReg .x8 <<< 1) (s.getReg .x6) + s.getMem (s.getReg .x9 + 120#64)) <<< 32) >>> 32 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ0 rfl (CodeAt.sub hc 313 7 (by decide)) s hpc (by simp only [Result.obligs, kQ0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tQ1 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 320) :
    ∃ t, Stp image b 2 (if s.getReg .x27 = 0#64 then 346 else 322) [.x10] s t ∧
      t.getReg .x10 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ1 rfl (CodeAt.sub hc 320 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ1.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tQ2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 322) :
    ∃ t, Stp image b 2 324 [.x10, .x11] s t ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ2 rfl (CodeAt.sub hc 322 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tQ3 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 325) (h0 : Ok (s.getReg .x10)) (h1 : Ok (s.getReg .x9 + 88#64)) (h2 : Ok (s.getReg .x9 + 104#64)) (h3 : Ok (s.getReg .x9 + 120#64)) (h4 : Ok ((BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3))) :
    ∃ t, Stp image b 14 339 [.x5, .x6, .x11, .x30, .x31] s t ∧
      t.getReg .x5 = (s.getMem (BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3) <<< 32) >>> 32 ∧
      t.getReg .x11 = (s.getMem (BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3) <<< 32) >>> 32 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ3 rfl (CodeAt.sub hc 325 14 (by decide)) s hpc (by simp only [Result.obligs, kQ3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h4, h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ3.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tQ4 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 339) (h0 : Ok (s.getReg .x19 + 120#64)) (h1 : Ok (s.getReg .x19 + 88#64)) :
    ∃ t, Stp image b 3 342 [.x6] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + 88#64 then s.getReg .x27 + 18446744073709551615#64 else if a = s.getReg .x19 + 120#64 then s.getReg .x11 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ4 rfl (CodeAt.sub hc 339 3 (by decide)) s hpc (by simp only [Result.obligs, kQ4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kQ4.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kQ4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tQ5 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 342) (h0 : Ok (s.getReg .x10 + 16#64)) :
    ∃ t, Stp image b 3 (if s.getReg .x5 = 0#64 then 320 else 345) [.x27] s t ∧
      t.getReg .x27 = s.getMem (s.getReg .x10 + 16#64) >>> 48 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ5 rfl (CodeAt.sub hc 342 3 (by decide)) s hpc (by simp only [Result.obligs, kQ5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ5.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tQ6 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 345) :
    ∃ t, Stp image b 1 82 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ6 rfl (CodeAt.sub hc 345 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ6.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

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
  refine ⟨_, ⟨symRun_reloc kX rfl (CodeAt.sub hc 346 14 (by decide)) s hpc (by simp only [Result.obligs, kX.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kX.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

end Alias29.Images.FieldTree.Sr.Top

end E1SrTopBlk

