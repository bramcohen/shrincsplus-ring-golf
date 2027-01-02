import Alias29SrLazyTree
import Alias29SrRead
/- Adapted from 2756 Match search routines. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
section E1SrBatchUBlk

/-! # Tree search, second phase: the straight-line blocks between the calls. `uN` starts at instruction `N` of `ms_search`. -/

namespace Alias29.Images.FieldTree.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open S
open Alias29.Images.Dp Alias29.Images.Startup
open Alias29.Images.Pk (allClob hashBufRange)
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

theorem evO (x y : Word) : BinOp.or.eval x y = x ||| y := rfl
theorem evLr (x y : Word) : BinOp.sll.eval x y = x <<< (y.toNat % 64) := rfl

abbrev cu200.res := eval% srRes {noAlias:=true} (bs 200 9) 9
theorem cu200 : symRun {noAlias:=true} (bs 200 9) 0x1000#64 9 = some cu200.res := rfl
theorem u200 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 200) (h0 : Ok ((((s.getReg .x8) <<< 1) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64))) (h1 : Ok (s.getReg .x9 + 120#64)) (h2 : Ok (s.getReg .x9 + 104#64)) :
    ∃ t, Stp image b 9 209 [.x5, .x6, .x26, .x27] s t ∧
      t.getReg .x5 = (((s.getReg .x8) <<< 1) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64) ∧
      t.getReg .x6 = s.getMem (s.getReg .x9 + 120#64) ∧
      t.getReg .x26 = 0#64 ∧
      t.getReg .x27 = ((s.getMem ((((s.getReg .x8) <<< 1) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64))) <<< 32) >>> 32 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu200 (subAt hc 200 9) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu200.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact ⟨h0, h1, h2⟩), rfl, rfl, rfl, rfl, memNil⟩

abbrev cu209.res := eval% srRes {noAlias:=true} (bs 209 1) 9
theorem cu209 : symRun {noAlias:=true} (bs 209 1) 0x1000#64 9 = some cu209.res := rfl
theorem u209 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 209) :
    ∃ t, Stp image b 1 (if s.getReg .x27 = 0#64 then 271 else 210) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu209 (subAt hc 209 1) hpc, memNil⟩

abbrev cu210.res := eval% srRes {noAlias:=true} (bs 210 1) 9
theorem cu210 : symRun {noAlias:=true} (bs 210 1) 0x1000#64 9 = some cu210.res := rfl
theorem u210 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 210) :
    ∃ t, Stp image b 1 211 [.x14] s t ∧
      t.getReg .x14 = 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu210 (subAt hc 210 1) hpc, rfl, memNil⟩

abbrev cu212.res := eval% srRes {noAlias:=true} (bs 212 2) 2
theorem cu212 : symRun {noAlias:=true} (bs 212 2) 0x1000#64 2 = some cu212.res := rfl
theorem u212 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 212) :
    ∃ t, Stp image b 2 214 [.x10, .x11] s t ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu212 (subAt hc 212 2) hpc, rfl, rfl, memNil⟩

abbrev cu215.res := eval% srRes {noAlias:=true} (bs 215 3) 3
theorem cu215 : symRun {noAlias:=true} (bs 215 3) 0x1000#64 3 = some cu215.res := rfl
theorem u215 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 215) :
    ∃ t, Stp image b 3 (if ((s.getReg .x8) <<< 1).toNat < (s.getReg .x20).toNat then 218 else 219) [.x5, .x31] s t ∧
      t.getReg .x5 = (s.getReg .x8) <<< 1 ∧
      t.getReg .x31 = s.getReg .x23 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu215 (subAt hc 215 3) hpc, rfl, rfl, memNil⟩

abbrev cu218.res := eval% srRes {noAlias:=true} (bs 218 1) 9
theorem cu218 : symRun {noAlias:=true} (bs 218 1) 0x1000#64 9 = some cu218.res := rfl
theorem u218 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 218) (h0 : Ok (s.getReg .x9 + 88#64)) :
    ∃ t, Stp image b 1 219 [.x31] s t ∧
      t.getReg .x31 = s.getMem (s.getReg .x9 + 88#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu218 (subAt hc 218 1) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu218.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact h0), rfl, memNil⟩

abbrev cu219.res := eval% srRes {noAlias:=true} (bs 219 10) 10
theorem cu219 : symRun {noAlias:=true} (bs 219 10) 0x1000#64 10 = some cu219.res := rfl
theorem u219 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 219) (h0 : Ok (((s.getReg .x5 ||| 1#64) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64) + ((s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3))) (h1 : Ok (s.getReg .x9 + 120#64)) (h2 : Ok (s.getReg .x9 + 104#64)) (h3 : Ok (s.getReg .x10)) :
    ∃ t, Stp image b 10 229 [.x5, .x6, .x30] s t ∧
      t.getReg .x5 = s.getMem (((s.getReg .x5 ||| 1#64) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64) + ((s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3)) ∧
      t.getReg .x6 = s.getMem (s.getReg .x9 + 120#64) ∧
      t.getReg .x30 = (s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu219 (subAt hc 219 10) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu219.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact ⟨h0, h1, h2, h3⟩), rfl, rfl, rfl, memNil⟩

abbrev cu229.res := eval% srRes {noAlias:=true} (bs 229 3) 3
theorem cu229 : symRun {noAlias:=true} (bs 229 3) 0x1000#64 3 = some cu229.res := rfl
theorem u229 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 229) (h0 : Ok (s.getReg .x2 + 112#64)) :
    ∃ t, Stp image b 3 232 [.x5] s t ∧
      t.getReg .x5 = ((s.getReg .x5) <<< 32) >>> 32 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 112#64 then ((s.getReg .x5) <<< 32) >>> 32 else s.getMem a := by
  refine ⟨_, mkStp cu229 (subAt hc 229 3) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu229.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact h0), rfl, fun a => by (simp only [Result.obligs, SymState.toState_getMem, cu229.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]) <;> rfl⟩

abbrev cu232.res := eval% srRes {noAlias:=true} (bs 232 2) 2
theorem cu232 : symRun {noAlias:=true} (bs 232 2) 0x1000#64 2 = some cu232.res := rfl
theorem u232 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 232) (h0 : Ok (s.getReg .x2 + 112#64)) :
    ∃ t, Stp image b 2 (if s.getMem (s.getReg .x2 + 112#64) = 0#64 then 261 else 234) [.x7] s t ∧
      t.getReg .x7 = s.getMem (s.getReg .x2 + 112#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu232 (subAt hc 232 2) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu232.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact h0), rfl, memNil⟩

abbrev cu234.res := eval% srRes {noAlias:=true} (bs 234 2) 2
theorem cu234 : symRun {noAlias:=true} (bs 234 2) 0x1000#64 2 = some cu234.res := rfl
theorem u234 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 234) (h0 : Ok (s.getReg .x9 + 16#64)) :
    ∃ t, Stp image b 2 (if s.getReg .x26 = s.getMem (s.getReg .x9 + 16#64) then 261 else 236) [.x5] s t ∧
      t.getReg .x5 = s.getMem (s.getReg .x9 + 16#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu234 (subAt hc 234 2) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu234.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact h0), rfl, memNil⟩

abbrev cu236.res := eval% srRes {noAlias:=true} (bs 236 9) 9
theorem cu236 : symRun {noAlias:=true} (bs 236 9) 0x1000#64 9 = some cu236.res := rfl
theorem u236 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 236) (h0 : ((s.getReg .x7 + 18446744073709551615#64) <<< 3) + 1196032#64 ≠ s.getReg .x2 + 128#64) (h1 : Ok (((s.getReg .x7 + 18446744073709551615#64) <<< 3) + 1196032#64)) (h2 : Ok (s.getReg .x2 + 128#64)) :
    ∃ t, Stp image b 9 245 [.x5, .x6, .x10, .x11] s t ∧
      t.getReg .x5 = s.getMem (((s.getReg .x7 + 18446744073709551615#64) <<< 3) + 1196032#64) ∧
      t.getReg .x6 = 1196032#64 ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = s.getReg .x7 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 128#64 then (s.getReg .x27 + 18446744073709551615#64) ||| ((s.getReg .x7 + 18446744073709551615#64) <<< 16) else s.getMem a := by
  refine ⟨_, mkStp cu236 (subAt hc 236 9) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu236.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact ⟨h0, h1, h2⟩), rfl, rfl, rfl, rfl, fun a => by (simp only [Result.obligs, SymState.toState_getMem, cu236.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]) <;> rfl⟩

abbrev cu246.res := eval% srRes {noAlias:=true} (bs 246 5) 5
theorem cu246 : symRun {noAlias:=true} (bs 246 5) 0x1000#64 5 = some cu246.res := rfl
theorem u246 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 246) (h0 : Ok (s.getReg .x2 + 112#64)) (h1 : Ok (s.getReg .x11 + 16#64)) :
    ∃ t, Stp image b 5 (if s.getReg .x5 = 0#64 then 251 else 255) [.x6] s t ∧
      t.getReg .x6 = s.getReg .x5 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 112#64 then (s.getMem (s.getReg .x11 + 16#64)) >>> 48 else s.getMem a := by
  refine ⟨_, mkStp cu246 (subAt hc 246 5) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu246.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact ⟨h0, h1⟩), rfl, fun a => by (simp only [Result.obligs, SymState.toState_getMem, cu246.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]) <;> rfl⟩

abbrev cu252.res := eval% srRes {noAlias:=true} (bs 252 1) 9
theorem cu252 : symRun {noAlias:=true} (bs 252 1) 0x1000#64 9 = some cu252.res := rfl
theorem u252 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 252) (h0 : Ok (s.getReg .x2 + 128#64)) :
    ∃ t, Stp image b 1 253 [.x12] s t ∧
      t.getReg .x12 = s.getMem (s.getReg .x2 + 128#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu252 (subAt hc 252 1) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu252.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact h0), rfl, memNil⟩

abbrev cu254.res := eval% srRes {noAlias:=true} (bs 254 1) 9
theorem cu254 : symRun {noAlias:=true} (bs 254 1) 0x1000#64 9 = some cu254.res := rfl
theorem u254 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 254) :
    ∃ t, Stp image b 1 255 [.x6] s t ∧
      t.getReg .x6 = s.getReg .x25 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu254 (subAt hc 254 1) hpc, rfl, memNil⟩

abbrev cu255.res := eval% srRes {noAlias:=true} (bs 255 6) 6
theorem cu255 : symRun {noAlias:=true} (bs 255 6) 0x1000#64 6 = some cu255.res := rfl
theorem u255 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 255) (h0 : Ok (((s.getReg .x26) <<< 3) + 1245184#64)) :
    ∃ t, Stp image b 6 232 [.x5, .x7, .x26] s t ∧
      t.getReg .x5 = ((s.getReg .x26) <<< 3) + 1245184#64 ∧
      t.getReg .x7 = (s.getReg .x26) <<< 3 ∧
      t.getReg .x26 = s.getReg .x26 + 1#64 ∧
      ∀ a, t.getMem a = if a = ((s.getReg .x26) <<< 3) + 1245184#64 then s.getReg .x6 else s.getMem a := by
  refine ⟨_, mkStp cu255 (subAt hc 255 6) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu255.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact h0), rfl, rfl, rfl, fun a => by (simp only [Result.obligs, SymState.toState_getMem, cu255.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]) <;> rfl⟩

abbrev cu261.res := eval% srRes {noAlias:=true} (bs 261 1) 9
theorem cu261 : symRun {noAlias:=true} (bs 261 1) 0x1000#64 9 = some cu261.res := rfl
theorem u261 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 261) :
    ∃ t, Stp image b 1 262 [.x14] s t ∧
      t.getReg .x14 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu261 (subAt hc 261 1) hpc, rfl, memNil⟩

abbrev cu263.res := eval% srRes {noAlias:=true} (bs 263 2) 2
theorem cu263 : symRun {noAlias:=true} (bs 263 2) 0x1000#64 2 = some cu263.res := rfl
theorem u263 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 263) (h0 : Ok (s.getReg .x9 + 16#64)) :
    ∃ t, Stp image b 2 (if s.getReg .x26 = s.getMem (s.getReg .x9 + 16#64) then 271 else 265) [.x5] s t ∧
      t.getReg .x5 = s.getMem (s.getReg .x9 + 16#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu263 (subAt hc 263 2) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu263.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact h0), rfl, memNil⟩

abbrev cu265.res := eval% srRes {noAlias:=true} (bs 265 2) 2
theorem cu265 : symRun {noAlias:=true} (bs 265 2) 0x1000#64 2 = some cu265.res := rfl
theorem u265 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 265) :
    ∃ t, Stp image b 2 267 [.x10, .x11] s t ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu265 (subAt hc 265 2) hpc, rfl, rfl, memNil⟩

abbrev cu268.res := eval% srRes {noAlias:=true} (bs 268 3) 3
theorem cu268 : symRun {noAlias:=true} (bs 268 3) 0x1000#64 3 = some cu268.res := rfl
theorem u268 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 268) (h0 : Ok (s.getReg .x10 + 16#64)) :
    ∃ t, Stp image b 3 209 [.x27] s t ∧
      t.getReg .x27 = (s.getMem (s.getReg .x10 + 16#64)) >>> 48 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu268 (subAt hc 268 3) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu268.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact h0), rfl, memNil⟩

abbrev cu273.res := eval% srRes {noAlias:=true} (bs 273 2) 2
theorem cu273 : symRun {noAlias:=true} (bs 273 2) 0x1000#64 2 = some cu273.res := rfl
theorem u273 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 273) :
    ∃ t, Stp image b 2 (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 275 else 276) [.x31] s t ∧
      t.getReg .x31 = s.getReg .x23 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu273 (subAt hc 273 2) hpc, rfl, memNil⟩

abbrev cu275.res := eval% srRes {noAlias:=true} (bs 275 1) 9
theorem cu275 : symRun {noAlias:=true} (bs 275 1) 0x1000#64 9 = some cu275.res := rfl
theorem u275 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 275) (h0 : Ok (s.getReg .x9 + 24#64)) :
    ∃ t, Stp image b 1 276 [.x31] s t ∧
      t.getReg .x31 = s.getMem (s.getReg .x9 + 24#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu275 (subAt hc 275 1) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu275.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact h0), rfl, memNil⟩

abbrev cu276.res := eval% srRes {noAlias:=true} (bs 276 2) 9
theorem cu276 : symRun {noAlias:=true} (bs 276 2) 0x1000#64 9 = some cu276.res := rfl
theorem u276 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 276) :
    ∃ t, Run image s t 5 ∧ t.pc = ad b 278 ∧ RegsPreserved [.x5, .x31] s t ∧
      t.getReg .x5 = s.getReg .x8 &&& 1#64 ∧
      t.getReg .x31 = s.getReg .x31 * (s.getReg .x8 &&& 1#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨cu276.res.steps, cu276.res.cycles, by decide, by decide, symRun_reloc cu276 rfl (subAt hc 276 2) s hpc (by trivial)⟩, ?_, SymState.regsPreserved rfl s _, rfl, rfl, memNil⟩
  rw [SymState.toState_pc]; dsimp only [cu276.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

abbrev cu278.res := eval% srRes {noAlias:=true} (bs 278 6) 6
theorem cu278 : symRun {noAlias:=true} (bs 278 6) 0x1000#64 6 = some cu278.res := rfl
theorem u278 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 278) (h0 : Ok (s.getReg .x9 + 56#64)) (h1 : Ok (s.getReg .x9 + 40#64)) :
    ∃ t, Stp image b 6 284 [.x5, .x6] s t ∧
      t.getReg .x5 = ((s.getReg .x8) <<< ((s.getMem (s.getReg .x9 + 40#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 56#64) ∧
      t.getReg .x6 = ((s.getReg .x8) <<< ((s.getMem (s.getReg .x9 + 40#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 56#64) + ((s.getReg .x31) <<< 3) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu278 (subAt hc 278 6) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu278.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact ⟨h0, h1⟩), rfl, rfl, memNil⟩

abbrev cu287.res := eval% srRes {noAlias:=true} (bs 287 5) 5
theorem cu287 : symRun {noAlias:=true} (bs 287 5) 0x1000#64 5 = some cu287.res := rfl
theorem u287 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 287) (h0 : Ok (s.getReg .x9 + 56#64)) :
    ∃ t, Stp image b 5 292 [.x11, .x12, .x14, .x15] s t ∧
      t.getReg .x11 = 1245184#64 ∧
      t.getReg .x12 = ((s.getReg .x26) <<< 3) + 1245184#64 ∧
      t.getReg .x14 = 48#64 ∧
      t.getReg .x15 = s.getMem (s.getReg .x9 + 56#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu287 (subAt hc 287 5) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu287.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact h0), rfl, rfl, rfl, rfl, memNil⟩

abbrev cu292.res := eval% srRes {noAlias:=true} (bs 292 1) 9
theorem cu292 : symRun {noAlias:=true} (bs 292 1) 0x1000#64 9 = some cu292.res := rfl
theorem u292 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 292) :
    ∃ t, Stp image b 1 (if (s.getReg .x11).toNat < (s.getReg .x12).toNat then 293 else 304) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu292 (subAt hc 292 1) hpc, memNil⟩

abbrev cu293.res := eval% srRes {noAlias:=true} (bs 293 9) 9
theorem cu293 : symRun {noAlias:=true} (bs 293 9) 0x1000#64 9 = some cu293.res := rfl
theorem u293 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 293) (h0 : Ok (s.getReg .x13 + ((((s.getMem (s.getReg .x11)) <<< 1) + s.getMem (s.getReg .x11)) <<< 3) + 16#64)) (h1 : Ok (s.getReg .x11)) :
    ∃ t, Stp image b 9 (if (s.getMem (s.getReg .x13 + ((((s.getMem (s.getReg .x11)) <<< 1) + s.getMem (s.getReg .x11)) <<< 3) + 16#64)) >>> 48 = 0#64 then 302 else 292) [.x5, .x10, .x11] s t ∧
      t.getReg .x5 = (s.getMem (s.getReg .x13 + ((((s.getMem (s.getReg .x11)) <<< 1) + s.getMem (s.getReg .x11)) <<< 3) + 16#64)) >>> 48 ∧
      t.getReg .x10 = s.getMem (s.getReg .x11) ∧
      t.getReg .x11 = s.getReg .x11 + 8#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu293 (subAt hc 293 9) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu293.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact ⟨h0, h1⟩), rfl, rfl, rfl, memNil⟩

abbrev cu303.res := eval% srRes {noAlias:=true} (bs 303 1) 9
theorem cu303 : symRun {noAlias:=true} (bs 303 1) 0x1000#64 9 = some cu303.res := rfl
theorem u303 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 303) :
    ∃ t, Stp image b 1 292 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu303 (subAt hc 303 1) hpc, memNil⟩

abbrev cu122.res := eval% srRes {noAlias:=true} (bs 122 3) 3
theorem cu122 : symRun {noAlias:=true} (bs 122 3) 0x1000#64 3 = some cu122.res := rfl
theorem u122 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 122) (h0 : Ok (s.getReg .x22 + ((s.getReg .x8) <<< 5))) :
    ∃ t, Stp image b 3 125 [.x5, .x24, .x25] s t ∧
      t.getReg .x5 = (s.getReg .x8) <<< 5 ∧
      t.getReg .x24 = s.getReg .x22 + ((s.getReg .x8) <<< 5) ∧
      t.getReg .x25 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 5)) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu122 (subAt hc 122 3) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu122.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact h0), rfl, rfl, rfl, memNil⟩

abbrev cu125.res := eval% srRes {noAlias:=true} (bs 125 1) 9
theorem cu125 : symRun {noAlias:=true} (bs 125 1) 0x1000#64 9 = some cu125.res := rfl
theorem u125 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 125) :
    ∃ t, Stp image b 1 (if (s.getReg .x25).toNat < (s.getReg .x21).toNat then 126 else 129) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu125 (subAt hc 125 1) hpc, memNil⟩

abbrev cu128.res := eval% srRes {noAlias:=true} (bs 128 1) 9
theorem cu128 : symRun {noAlias:=true} (bs 128 1) 0x1000#64 9 = some cu128.res := rfl
theorem u128 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 128) :
    ∃ t, Stp image b 1 125 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu128 (subAt hc 128 1) hpc, memNil⟩

abbrev cu129.res := eval% srRes {noAlias:=true} (bs 129 3) 3
theorem cu129 : symRun {noAlias:=true} (bs 129 3) 0x1000#64 3 = some cu129.res := rfl
theorem u129 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 129) (h0 : Ok (s.getReg .x24 + 8#64)) :
    ∃ t, Stp image b 3 132 [.x5, .x26] s t ∧
      t.getReg .x5 = 1245184#64 ∧
      t.getReg .x26 = 0#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x24 + 8#64 then s.getReg .x25 else s.getMem a := by
  refine ⟨_, mkStp cu129 (subAt hc 129 3) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu129.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact h0), rfl, rfl, fun a => by (simp only [Result.obligs, SymState.toState_getMem, cu129.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]) <;> rfl⟩

abbrev cu136.res := eval% srRes {noAlias:=true} (bs 136 1) 9
theorem cu136 : symRun {noAlias:=true} (bs 136 1) 0x1000#64 9 = some cu136.res := rfl
theorem u136 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 136) :
    ∃ t, Stp image b 1 271 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu136 (subAt hc 136 1) hpc, memNil⟩

abbrev cu137.res := eval% srRes {noAlias:=true} (bs 137 3) 3
theorem cu137 : symRun {noAlias:=true} (bs 137 3) 0x1000#64 3 = some cu137.res := rfl
theorem u137 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 137) (h0 : Ok (s.getReg .x22 + ((s.getReg .x8) <<< 5))) :
    ∃ t, Stp image b 3 140 [.x5, .x24, .x25] s t ∧
      t.getReg .x5 = (s.getReg .x8) <<< 5 ∧
      t.getReg .x24 = s.getReg .x22 + ((s.getReg .x8) <<< 5) ∧
      t.getReg .x25 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 5)) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu137 (subAt hc 137 3) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu137.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact h0), rfl, rfl, rfl, memNil⟩

abbrev cu140.res := eval% srRes {noAlias:=true} (bs 140 2) 2
theorem cu140 : symRun {noAlias:=true} (bs 140 2) 0x1000#64 2 = some cu140.res := rfl
theorem u140 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 140) (h0 : Ok (s.getReg .x9 + 16#64)) :
    ∃ t, Stp image b 2 (if (s.getReg .x25).toNat < (s.getMem (s.getReg .x9 + 16#64)).toNat then 142 else 168) [.x5] s t ∧
      t.getReg .x5 = s.getMem (s.getReg .x9 + 16#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu140 (subAt hc 140 2) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu140.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact h0), rfl, memNil⟩

abbrev cu142.res := eval% srRes {noAlias:=true} (bs 142 2) 2
theorem cu142 : symRun {noAlias:=true} (bs 142 2) 0x1000#64 2 = some cu142.res := rfl
theorem u142 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 142) (h0 : Ok (s.getReg .x24 + 24#64)) :
    ∃ t, Stp image b 2 (if s.getMem (s.getReg .x24 + 24#64) = 0#64 then 144 else 164) [.x7] s t ∧
      t.getReg .x7 = s.getMem (s.getReg .x24 + 24#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu142 (subAt hc 142 2) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu142.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact h0), rfl, memNil⟩

abbrev cu144.res := eval% srRes {noAlias:=true} (bs 144 7) 7
theorem cu144 : symRun {noAlias:=true} (bs 144 7) 0x1000#64 7 = some cu144.res := rfl
theorem u144 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 144) (h0 : Ok (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 40#64)) (h1 : Ok (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 8#64)) (h2 : Ok (s.getReg .x24 + 8#64)) :
    ∃ t, Stp image b 7 (if (s.getMem (s.getReg .x24 + 8#64)).toNat < (s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 8#64) + s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 40#64)).toNat then 151 else 168) [.x5, .x6, .x7, .x28, .x29] s t ∧
      t.getReg .x5 = s.getMem (s.getReg .x24 + 8#64) ∧
      t.getReg .x6 = s.getReg .x22 + ((s.getReg .x8) <<< 6) ∧
      t.getReg .x7 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 8#64) ∧
      t.getReg .x28 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 40#64) ∧
      t.getReg .x29 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 8#64) + s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 40#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu144 (subAt hc 144 7) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu144.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact ⟨h0, h1, h2⟩), rfl, rfl, rfl, rfl, rfl, memNil⟩

abbrev cu151.res := eval% srRes {noAlias:=true} (bs 151 3) 3
theorem cu151 : symRun {noAlias:=true} (bs 151 3) 0x1000#64 3 = some cu151.res := rfl
theorem u151 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 151) :
    ∃ t, Stp image b 3 (if s.getReg .x5 &&& 1#64 = 0#64 then 155 else 154) [.x6, .x10] s t ∧
      t.getReg .x6 = s.getReg .x5 &&& 1#64 ∧
      t.getReg .x10 = (s.getReg .x5) >>> 1 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu151 (subAt hc 151 3) hpc, rfl, rfl, memNil⟩

abbrev cu154.res := eval% srRes {noAlias:=true} (bs 154 1) 9
theorem cu154 : symRun {noAlias:=true} (bs 154 1) 0x1000#64 9 = some cu154.res := rfl
theorem u154 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 154) :
    ∃ t, Stp image b 1 155 [.x7] s t ∧
      t.getReg .x7 = s.getReg .x28 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu154 (subAt hc 154 1) hpc, rfl, memNil⟩

abbrev cu155.res := eval% srRes {noAlias:=true} (bs 155 1) 9
theorem cu155 : symRun {noAlias:=true} (bs 155 1) 0x1000#64 9 = some cu155.res := rfl
theorem u155 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 155) :
    ∃ t, Stp image b 1 (if (s.getReg .x10).toNat < (s.getReg .x7).toNat then 159 else 156) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu155 (subAt hc 155 1) hpc, memNil⟩

abbrev cu156.res := eval% srRes {noAlias:=true} (bs 156 3) 3
theorem cu156 : symRun {noAlias:=true} (bs 156 3) 0x1000#64 3 = some cu156.res := rfl
theorem u156 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 156) (h0 : Ok (s.getReg .x24 + 8#64)) :
    ∃ t, Stp image b 3 140 [.x5] s t ∧
      t.getReg .x5 = s.getReg .x5 + 1#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x24 + 8#64 then s.getReg .x5 + 1#64 else s.getMem a := by
  refine ⟨_, mkStp cu156 (subAt hc 156 3) hpc (by (simp only [Result.obligs, SymState.toState_getMem, cu156.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]); exact h0), rfl, fun a => by (simp only [Result.obligs, SymState.toState_getMem, cu156.res, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO, eL16, eL32, eL6, eL5, eL3, eL1, eR32, eR48, BitVec.add_zero] <;> try simp only [evLr]) <;> rfl⟩

abbrev cu159.res := eval% srRes {noAlias:=true} (bs 159 3) 3
theorem cu159 : symRun {noAlias:=true} (bs 159 3) 0x1000#64 3 = some cu159.res := rfl
theorem u159 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 159) :
    ∃ t, Stp image b 3 162 [.x8, .x9] s t ∧
      t.getReg .x8 = ((s.getReg .x8) <<< 1) + s.getReg .x6 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu159 (subAt hc 159 3) hpc, rfl, rfl, memNil⟩

abbrev cu163.res := eval% srRes {noAlias:=true} (bs 163 1) 9
theorem cu163 : symRun {noAlias:=true} (bs 163 1) 0x1000#64 9 = some cu163.res := rfl
theorem u163 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 163) :
    ∃ t, Stp image b 1 140 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu163 (subAt hc 163 1) hpc, memNil⟩

abbrev cu167.res := eval% srRes {noAlias:=true} (bs 167 1) 9
theorem cu167 : symRun {noAlias:=true} (bs 167 1) 0x1000#64 9 = some cu167.res := rfl
theorem u167 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 167) :
    ∃ t, Stp image b 1 140 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, mkStp cu167 (subAt hc 167 1) hpc, memNil⟩

end Alias29.Images.FieldTree.Sr

end E1SrBatchUBlk


