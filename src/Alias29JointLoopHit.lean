import Alias29JointLoop
/- Adapted from 2756 Match search routines and S2795 word helpers. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Pre (htCarryT)
open Pk (allClob)
open Startup ShrincsGolfCandidate.S2795.Wire Alias29.Images.FieldTree.Sr
open Alias29.Images.FieldTree.Sr
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree Alias29.Images.Dp
open Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr.Z

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
variable {U : Up} {F pt EB N : Nat} {P : Nat → Node} {v : Node}
/-! ### Start -/

/-- Place of the partner's value after `st` half-steps of the root. -/
abbrev ptU (st : Nat) : Nat := if st % 2 = 1 then UB + 32 else UB + 16

theorem pA_run (s : MachineState) (hpc : s.pc = u1P 0) (A e st : Nat) (h24 : s.getReg .x24 = BitVec.ofNat 64 A) (hA : A % 8 = 0 ∧ A + 32 ≤ 2 ^ 24)
    (he : s.getMem (BitVec.ofNat 64 (A + 16)) = BitVec.ofNat 64 e) (hs : s.getMem (BitVec.ofNat 64 (A + 8)) = BitVec.ofNat 64 st) :
    ∃ t k, k ≤ 14 ∧ Steps Sign.image s k k t ∧ t.pc = u1P 14 ∧ t.getReg .x27 = BitVec.ofNat 64 UB ∧ t.getReg .x5 = BitVec.ofNat 64 (st % 2) ∧ t.getReg .x7 = BitVec.ofNat 64 e ∧
      t.getReg .x10 = BitVec.ofNat 64 (if st % 2 = 1 then e else 2 ^ 64 - 1) ∧ t.getReg .x11 = BitVec.ofNat 64 (if st % 2 = 1 then 2 ^ 64 - 1 else e) ∧
      t.getReg .x30 = BitVec.ofNat 64 (fixA (ptU st)) ∧ t.getReg .x31 = BitVec.ofNat 64 (ptU st) ∧ RegsPreserved [.x5, .x7, .x10, .x11, .x27, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e8 : s.getReg .x24 + 8#64 = BitVec.ofNat 64 (A + 8) := by rw [h24]; exact (BitVec.ofNat_add ..).symm
  have e16 : s.getReg .x24 + 16#64 = BitVec.ofNat 64 (A + 16) := by rw [h24]; exact (BitVec.ofNat_add ..).symm
  have sA : Steps Sign.image s 10 10 _ := u1_steps 0 10 pA (by decide) s hpc (by
    simp only [Result.obligs, pA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e8, e16, av (n := A + 8) (by omega) (by omega), av (n := A + 16) (by omega) (by omega), and_true])
  have a7 : (pA.res.toState s).getReg .x7 = BitVec.ofNat 64 e := by change s.getMem (s.getReg .x24 + 16#64) = _; rw [e16, he]
  have a10 : (pA.res.toState s).getReg .x10 = BitVec.ofNat 64 e := a7
  have a5 : (pA.res.toState s).getReg .x5 = BitVec.ofNat 64 (st % 2) := by change s.getMem (s.getReg .x24 + 8#64) &&& 1#64 = _; rw [e8, hs, and1]
  have aP : (pA.res.toState s).pc = if st % 2 = 1 then u1P 14 else u1P 10 := by
    have : (pA.res.toState s).pc = if ((pA.res.toState s).getReg .x5 != 0#64) = true then u1P 14 else u1P 10 := congrArg₂ (ite _) (by simp only [E.eval] <;> decide) (by simp only [E.eval] <;> decide)
    rw [this, a5]; exact if_congr (odd_ne st) rfl rfl
  have a27 : (pA.res.toState s).getReg .x27 = BitVec.ofNat 64 UB := by simp only [Result.toState_getReg, pA.res, RegFile.get, E.eval] <;> decide
  have a11 : (pA.res.toState s).getReg .x11 = BitVec.ofNat 64 (2 ^ 64 - 1) := by simp only [Result.toState_getReg, pA.res, RegFile.get, E.eval] <;> decide
  have a30 : (pA.res.toState s).getReg .x30 = BitVec.ofNat 64 (UB + 16) := by simp only [Result.toState_getReg, pA.res, RegFile.get, E.eval] <;> decide
  have a31 : (pA.res.toState s).getReg .x31 = BitVec.ofNat 64 (UB + 32) := by simp only [Result.toState_getReg, pA.res, RegFile.get, E.eval] <;> decide
  have aR : RegsPreserved [.x5, .x7, .x10, .x11, .x27, .x30, .x31] s (pA.res.toState s) := SymState.regsPreserved rfl s _
  have aM : ∀ a, (pA.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize pA.res.toState s = u at *
  by_cases h : st % 2 = 1
  · simp only [ptU, if_pos h] at aP ⊢
    exact ⟨u, 10, by decide, sA, aP, a27, a5, a7, a10, a11, a30, a31, aR, aM⟩
  · simp only [ptU, if_neg h] at aP ⊢
    have sB : Steps Sign.image u 4 4 _ := u1_steps 10 4 pB (by decide) u aP (by simp [Result.obligs, pB.res, Oblig.all])
    have bR : RegsPreserved [.x10, .x11, .x30, .x31] u (pB.res.toState u) := SymState.regsPreserved rfl u _
    refine ⟨_, 14, le_rfl, sA.trans sB, by simp only [Result.toState_pc, pB.res, E.eval] <;> decide, (bR _ (by decide)).trans a27, (bR _ (by decide)).trans a5, (bR _ (by decide)).trans a7, ?_, ?_, ?_, ?_,
      fun r hr => by rw [bR.mono (c₂ := [.x5, .x7, .x10, .x11, .x27, .x30, .x31]) (by decide) r hr, aR r hr], fun a => (SymState.memEq_of_nil rfl u _ a).trans (aM a)⟩
    · simp only [Result.toState_getReg, pB.res, RegFile.get, E.eval] <;> decide
    · simp only [Result.toState_getReg, pB.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, a7]
    · simp only [Result.toState_getReg, pB.res, RegFile.get, E.eval, BinOp.eval, a27] <;> decide
    · simp only [Result.toState_getReg, pB.res, RegFile.get, E.eval, BinOp.eval, a27] <;> decide

/-- After `ms_kids`: base of the partners to s9, fixed entry to a0. -/
theorem pD_run (s : MachineState) (hpc : s.pc = u1P 15) (st : Nat) (h5 : s.getReg .x5 = BitVec.ofNat 64 (st % 2)) :
    ∃ t k, k ≤ 4 ∧ Steps Sign.image s k k t ∧ t.pc = u1P 19 ∧ t.getReg .x25 = (if st % 2 = 1 then s.getReg .x11 else s.getReg .x10) ∧
      t.getReg .x10 = (if st % 2 = 1 then s.getReg .x10 else s.getReg .x11) ∧ RegsPreserved [.x10, .x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have sD : Steps Sign.image s 2 2 _ := u1_steps 15 2 pD (by decide) s hpc (by simp [Result.obligs, pD.res, Oblig.all])
  have dP : (pD.res.toState s).pc = if st % 2 = 1 then u1P 19 else u1P 17 := by
    have : (pD.res.toState s).pc = if (s.getReg .x5 != 0#64) = true then u1P 19 else u1P 17 := congrArg₂ (ite _) (by simp only [E.eval] <;> decide) (by simp only [E.eval] <;> decide)
    rw [this, h5]; exact if_congr (odd_ne st) rfl rfl
  have d25 : (pD.res.toState s).getReg .x25 = s.getReg .x11 := by simp only [Result.toState_getReg, pD.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
  have dR : RegsPreserved [.x25] s (pD.res.toState s) := SymState.regsPreserved rfl s _
  have dM : ∀ a, (pD.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize pD.res.toState s = u at *
  by_cases h : st % 2 = 1
  · simp only [if_pos h] at dP ⊢
    exact ⟨u, 2, by decide, sD, dP, d25, dR _ (by decide), dR.mono (by decide), dM⟩
  · simp only [if_neg h] at dP ⊢
    have sE : Steps Sign.image u 2 2 _ := u1_steps 17 2 pE (by decide) u dP (by simp [Result.obligs, pE.res, Oblig.all])
    have eR : RegsPreserved [.x10, .x25] u (pE.res.toState u) := SymState.regsPreserved rfl u _
    refine ⟨_, 4, le_rfl, sD.trans sE, by simp only [Result.toState_pc, pE.res, E.eval] <;> decide, ?_, ?_,
      fun r hr => by rw [eR r hr, dR.mono (c₂ := [.x10, .x25]) (by decide) r hr], fun a => (SymState.memEq_of_nil rfl u _ a).trans (dM a)⟩
    · simp only [Result.toState_getReg, pE.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, dR .x10 (by decide)]
    · simp only [Result.toState_getReg, pE.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, dR .x11 (by decide)]

/-- The fixed value, the index and the place of the partner. -/
theorem pF_run (s : MachineState) (hpc : s.pc = u1P 19) (A q pt e : Nat) (hA : A % 8 = 0 ∧ A + 16 ≤ 2 ^ 24) (hq : q % 8 = 0 ∧ q + 16 ≤ 2 ^ 24)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 A) (h30 : s.getReg .x30 = BitVec.ofNat 64 q) (h31 : s.getReg .x31 = BitVec.ofNat 64 pt) (h7 : s.getReg .x7 = BitVec.ofNat 64 e)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) : ∃ t, Steps Sign.image s 6 6 t ∧ t.pc = u1P 25 ∧ RegsPreserved [.x5, .x6] s t ∧
    ∀ a, t.getMem a = if a = BitVec.ofNat 64 (UB + 136) then BitVec.ofNat 64 pt else if a = BitVec.ofNat 64 (UB + 128) then BitVec.ofNat 64 e else
      if a = BitVec.ofNat 64 (q + 8) then s.getMem (BitVec.ofNat 64 (A + 8)) else if a = BitVec.ofNat 64 q then s.getMem (BitVec.ofNat 64 A) else s.getMem a := by
  have e1 : s.getReg .x10 + 8#64 = BitVec.ofNat 64 (A + 8) := by rw [h10]; exact (BitVec.ofNat_add ..).symm
  have e2 : s.getReg .x30 + 8#64 = BitVec.ofNat 64 (q + 8) := by rw [h30]; exact (BitVec.ofNat_add ..).symm
  have e3 : s.getReg .x30 + 0#64 = BitVec.ofNat 64 q := by rw [h30, BitVec.add_zero]
  have e4 : s.getReg .x10 + 0#64 = BitVec.ofNat 64 A := by rw [h10, BitVec.add_zero]
  have sF : Steps Sign.image s 4 4 _ := u1_steps 19 4 pF (by decide) s hpc (by
    simp only [Result.obligs, pF.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1, e2, e3, e4, av hA.1 (by omega), av hq.1 (by omega), av (n := A + 8) (by omega) (by omega),
      av (n := q + 8) (by omega) (by omega), and_true])
  have fP : (pF.res.toState s).pc = u1P 23 := by simp only [Result.toState_pc, pF.res, E.eval] <;> decide
  have fR : RegsPreserved [.x5, .x6] s (pF.res.toState s) := SymState.regsPreserved rfl s _
  have fM : ∀ a, (pF.res.toState s).getMem a = if a = BitVec.ofNat 64 (q + 8) then s.getMem (BitVec.ofNat 64 (A + 8)) else if a = BitVec.ofNat 64 q then s.getMem (BitVec.ofNat 64 A) else s.getMem a := fun a => by
    rw [← e1, ← e2, ← e3, ← h10]; rfl
  generalize pF.res.toState s = u at *
  have g27 := (fR .x27 (by decide)).trans h27
  refine ⟨_, sF.trans (u1_steps 23 2 pG (by decide) u fP ?_), by simp only [Result.toState_pc, pG.res, E.eval] <;> decide,
    fun r hr => (SymState.regsPreserved (clob := []) rfl u _ r (by simp)).trans (fR r hr), fun a => ?_⟩
  · simp only [Result.obligs, pG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g27]; decide
  · rw [← fM a, ← ubA, ← ubA, ← g27, ← h31, ← h7, ← fR .x31 (by decide), ← fR .x7 (by decide)]; rfl

theorem pH_run (s : MachineState) (hpc : s.pc = u1P 25) (A : Nat) (h24 : s.getReg .x24 = BitVec.ofNat 64 A) (hA : A % 8 = 0 ∧ A + 32 ≤ 2 ^ 24) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) :
    ∃ t, Steps Sign.image s 3 3 t ∧ t.pc = Sign.PC_CODE_sg_mt_pad ∧ t.getReg .x1 = u1P 28 ∧ t.getReg .x8 = s.getMem (BitVec.ofNat 64 (A + 24)) ∧ t.getReg .x26 = ub s 112 ∧
      RegsPreserved [.x1, .x8, .x26] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e1 : s.getReg .x24 + 24#64 = BitVec.ofNat 64 (A + 24) := by rw [h24]; exact (BitVec.ofNat_add ..).symm
  refine ⟨_, u1_steps 25 3 pH (by decide) s hpc ?_, by simp only [Result.toState_pc, pH.res, E.eval] <;> decide, by simp only [Result.toState_getReg, pH.res, RegFile.get, E.eval] <;> decide, ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, pH.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1, av (n := A + 24) (by omega) (by omega), h27, and_true, true_and]; decide
  · change s.getMem (s.getReg .x24 + 24#64) = _; rw [e1]
  · change s.getMem (s.getReg .x27 + 112#64) = _; rw [h27, ubA]

theorem pC_run (s : MachineState) (hpc : s.pc = u1P 14) : ∃ t, Steps Sign.image s 1 1 t ∧ t.pc = ad Sign.PC_CODE_ms_search 366 ∧ t.getReg .x1 = u1P 15 ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, u1_steps 14 1 pC (by decide) s hpc (by simp [Result.obligs, pC.res, Oblig.all]), by simp only [Result.toState_pc, pC.res, E.eval] <;> decide,
    by simp only [Result.toState_getReg, pC.res, RegFile.get, E.eval] <;> decide, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-! ### The two ways out -/

/-- s1, s5 and s7 of `ms_search` again: `tb` at `F + 104`, row 0 of the table. -/
theorem eA_run (s : MachineState) (hpc : s.pc = u1P 36) (A F tb n : Nat) (h24 : s.getReg .x24 = BitVec.ofNat 64 A) (hA : A % 8 = 0 ∧ A + 32 ≤ 2 ^ 24) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB)
    (h26 : s.getReg .x26 = BitVec.ofNat 64 n) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hF : F % 8 = 0 ∧ F + 112 ≤ 2 ^ 24) (ht : tb % 8 = 0 ∧ tb + 24 ≤ 2 ^ 24)
    (hm : s.getMem (BitVec.ofNat 64 (F + 104)) = BitVec.ofNat 64 tb) (n1 : F + 104 ≠ UB + 112) (n2 : F + 104 ≠ A + 24) (n3 : tb + 8 ≠ UB + 112 ∧ tb + 16 ≠ UB + 112) (n4 : tb + 8 ≠ A + 24 ∧ tb + 16 ≠ A + 24) :
    ∃ t, Steps Sign.image s 7 7 t ∧ t.pc = ad Sign.PC_CODE_ms_search 48 ∧ t.getReg .x8 = 1#64 ∧ t.getReg .x9 = BitVec.ofNat 64 tb ∧ t.getReg .x21 = s.getMem (BitVec.ofNat 64 (tb + 8)) ∧
      t.getReg .x23 = s.getMem (BitVec.ofNat 64 (tb + 16)) ∧ RegsPreserved [.x8, .x9, .x21, .x23] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (A + 24) then 0#64 else if a = BitVec.ofNat 64 (UB + 112) then BitVec.ofNat 64 n else s.getMem a := by
  have hB : UB = 0x4900 := rfl
  have e1 : s.getReg .x24 + 24#64 = BitVec.ofNat 64 (A + 24) := by rw [h24]; exact (BitVec.ofNat_add ..).symm
  have sA : Steps Sign.image s 2 2 _ := u1_steps 36 2 eA (by decide) s hpc (by
    simp only [Result.obligs, eA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1, av (n := A + 24) (by omega) (by omega), h27, and_true, true_and]; decide)
  have aP : (eA.res.toState s).pc = u1P 38 := by simp only [Result.toState_pc, eA.res, E.eval] <;> decide
  have aR : ∀ r, (eA.res.toState s).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have aM : ∀ a, (eA.res.toState s).getMem a = if a = BitVec.ofNat 64 (A + 24) then 0#64 else if a = BitVec.ofNat 64 (UB + 112) then BitVec.ofNat 64 n else s.getMem a := fun a => by
    rw [← e1, ← ubA, ← h27, ← h26]; rfl
  generalize eA.res.toState s = u at *
  have k : ∀ x, x < 2 ^ 64 → x ≠ A + 24 → x ≠ UB + 112 → u.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := fun x h0 h1 h2 => by
    rw [aM, if_neg (ofN_ne h0 (by omega) h1), if_neg (ofN_ne h0 (by omega) h2)]
  have f1 : u.getMem (u.getReg .x2 + 104#64) = BitVec.ofNat 64 tb := by
    rw [aR, h2, show BitVec.ofNat 64 F + 104#64 = BitVec.ofNat 64 (F + 104) from (BitVec.ofNat_add ..).symm, k _ (by omega) n2 n1, hm]
  have f0 : accessValid (u.getReg .x2 + 104#64) 8 = true := by
    rw [aR, h2, show BitVec.ofNat 64 F + 104#64 = BitVec.ofNat 64 (F + 104) from (BitVec.ofNat_add ..).symm]; exact av (by omega) (by omega)
  have t1 : BitVec.ofNat 64 tb + 8#64 = BitVec.ofNat 64 (tb + 8) := (BitVec.ofNat_add ..).symm
  have t2 : BitVec.ofNat 64 tb + 16#64 = BitVec.ofNat 64 (tb + 16) := (BitVec.ofNat_add ..).symm
  refine ⟨_, sA.trans (u1_steps 38 5 eB (by decide) u aP ?_), by simp only [Result.toState_pc, eB.res, E.eval] <;> decide, rfl, f1, ?_, ?_,
    fun r hr => (SymState.regsPreserved (clob := [.x8, .x9, .x21, .x23]) rfl u _ r hr).trans (aR r), fun a => (SymState.memEq_of_nil rfl u _ a).trans (aM a)⟩
  · simp only [Result.obligs, eB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, f0, f1, t1, t2, av (n := tb + 8) (by omega) (by omega), av (n := tb + 16) (by omega) (by omega), and_true]
  · change u.getMem (u.getMem (u.getReg .x2 + 104#64) + 8#64) = _; rw [f1, t1, k _ (by omega) n4.1 n3.1]
  · change u.getMem (u.getMem (u.getReg .x2 + 104#64) + 16#64) = _; rw [f1, t2, k _ (by omega) n4.2 n3.2]

theorem quot24 (x : Nat) (hx : x < 2 ^ 32) : rv64_divu (BitVec.ofNat 64 (24 * (x + 1))) 24#64 + 18446744073709551615#64 = BitVec.ofNat 64 x := by
  have : rv64_divu (BitVec.ofNat 64 (24 * (x + 1))) 24#64 = BitVec.ofNat 64 (x + 1) := by
    unfold rv64_divu
    rw [if_neg (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, bv_ofNat_toNat_of_lt (by omega : 24 * (x + 1) < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : x + 1 < 2 ^ 64)]
    exact Nat.mul_div_cancel_left (x + 1) (show 0 < 24 by decide)
  rw [this, ofN_dec]

/-- `u_hit` up to the stores: t1 = left entry, t0 = right entry. -/
theorem hA_run (s : MachineState) (hpc : s.pc = Sign.PC_CODE_u_hit) (EB x e st : Nat) (hx : x < 2 ^ 32) (h25 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 EB) (h21 : s.getReg .x21 = BitVec.ofNat 64 (EB + 24 * x))
    (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (he : ub s 128 = BitVec.ofNat 64 e) (hp : ub s 136 = BitVec.ofNat 64 (ptU st)) :
    ∃ t k c, k ≤ 11 ∧ c ≤ 70 ∧ Steps Sign.image s k c t ∧ t.pc = uhP 11 ∧ t.getReg .x6 = BitVec.ofNat 64 (prU st e x).1 ∧ t.getReg .x5 = BitVec.ofNat 64 (prU st e x).2 ∧
      RegsPreserved [.x5, .x6, .x7, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have d : s.getReg .x21 - s.getReg .x25 = BitVec.ofNat 64 (24 * (x + 1)) := by
    rw [h21, BitVec.ofNat_add, ← h25, show 24 * (x + 1) = 24 * x + 24 by omega, BitVec.ofNat_add]; bv_omega
  have m1 : s.getMem (s.getReg .x27 + 128#64) = BitVec.ofNat 64 e := by rw [h27, ubA]; exact he
  have m2 : s.getMem (s.getReg .x27 + 136#64) = BitVec.ofNat 64 (ptU st) := by rw [h27, ubA]; exact hp
  have sA := uh_steps 0 8 hA (by decide) s (hpc.trans (by decide)) (by simp only [Result.obligs, hA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h27]; decide)
  have hc : hA.res.steps = 8 ∧ hA.res.cycles ≤ 67 := by decide
  have a5 : (hA.res.toState s).getReg .x5 = BitVec.ofNat 64 x := by
    change rv64_divu (s.getReg .x21 - s.getReg .x25) 24#64 + 18446744073709551615#64 = _; rw [d, quot24 x hx]
  have a6 : (hA.res.toState s).getReg .x6 = BitVec.ofNat 64 e := m1
  have aP : (hA.res.toState s).pc = if st % 2 = 1 then uhP 11 else uhP 8 := by
    have : (hA.res.toState s).pc = if (s.getMem (s.getReg .x27 + 136#64) == s.getReg .x27 + 32#64) = true then uhP 11 else uhP 8 := congrArg₂ (ite _) (by simp only [E.eval] <;> decide) (by simp only [E.eval] <;> decide)
    rw [this, m2, h27, ubA]
    by_cases h : st % 2 = 1
    · simp only [ptU, if_pos h]; rfl
    · simp only [ptU, if_neg h]; rfl
  have aR : RegsPreserved [.x5, .x6, .x7, .x28] s (hA.res.toState s) := SymState.regsPreserved rfl s _
  have aM : ∀ a, (hA.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize hA.res.toState s = u at *
  by_cases h : st % 2 = 1
  · simp only [prU, if_pos h] at aP ⊢
    exact ⟨u, _, _, by omega, by omega, sA, aP, a6, a5, aR, aM⟩
  · simp only [prU, if_neg h] at aP ⊢
    have sB : Steps Sign.image u 3 3 _ := uh_steps 8 3 hB (by decide) u aP (by simp [Result.obligs, hB.res, Oblig.all])
    refine ⟨_, _, _, by omega, by omega, sA.trans sB, by simp only [Result.toState_pc, hB.res, E.eval] <;> decide, ?_, ?_,
      fun r hr => (SymState.regsPreserved (clob := [.x5, .x6, .x7, .x28]) rfl u _ r hr).trans (aR r hr), fun a => (SymState.memEq_of_nil rfl u _ a).trans (aM a)⟩
    · simp only [Result.toState_getReg, hB.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, a5]
    · simp only [Result.toState_getReg, hB.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, a6]

/-- `u_hit` from the stores to its last jump. -/
theorem hC_run (s : MachineState) (hpc : s.pc = uhP 11) (H F tb : Nat) (h19 : s.getReg .x19 = BitVec.ofNat 64 H) (hH : H % 8 = 0 ∧ UB + 152 ≤ H) (hH2 : H + 128 ≤ F) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hF8 : F % 8 = 0) (ht : tb % 8 = 0 ∧ tb + 24 ≤ 2 ^ 24) (hFt : F + 144 ≤ tb) (hw : ub s 144 = 0#64)
    (hm : s.getMem (BitVec.ofNat 64 (F + 104)) = BitVec.ofNat 64 tb) :
    ∃ t, Steps Sign.image s 9 9 t ∧ t.pc = uhP 20 ∧ t.getReg .x9 = BitVec.ofNat 64 tb ∧ t.getReg .x21 = s.getMem (BitVec.ofNat 64 (tb + 8)) ∧
      t.getReg .x23 = s.getMem (BitVec.ofNat 64 (tb + 16)) ∧ RegsPreserved [.x5, .x6, .x9, .x21, .x23] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (UB + 144) then 1#64 else if a = BitVec.ofNat 64 (H + 120) then s.getReg .x5 else if a = BitVec.ofNat 64 (H + 88) then s.getReg .x6 else s.getMem a := by
  have hB' : UB = 0x4900 := rfl
  have e1 : s.getReg .x19 + 88#64 = BitVec.ofNat 64 (H + 88) := by rw [h19]; exact (BitVec.ofNat_add ..).symm
  have e2 : s.getReg .x19 + 120#64 = BitVec.ofNat 64 (H + 120) := by rw [h19]; exact (BitVec.ofNat_add ..).symm
  have sC : Steps Sign.image s 2 2 _ := uh_steps 11 2 hC (by decide) s hpc (by
    simp only [Result.obligs, hC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1, e2, av (n := H + 88) (by omega) (by omega), av (n := H + 120) (by omega) (by omega), and_true])
  have cP : (hC.res.toState s).pc = uhP 13 := by simp only [Result.toState_pc, hC.res, E.eval] <;> decide
  have cR : ∀ r, (hC.res.toState s).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have cM : ∀ a, (hC.res.toState s).getMem a = if a = BitVec.ofNat 64 (H + 120) then s.getReg .x5 else if a = BitVec.ofNat 64 (H + 88) then s.getReg .x6 else s.getMem a := fun a => by
    rw [← e1, ← e2]; rfl
  generalize hC.res.toState s = u at *
  have u27 := (cR .x27).trans h27
  have sD : Steps Sign.image u 1 1 _ := uh_steps 13 1 hD (by decide) u cP (by simp only [Result.obligs, hD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u27]; decide)
  have dP : (hD.res.toState u).pc = uhP 14 := by simp only [Result.toState_pc, hD.res, E.eval] <;> decide
  have dR : RegsPreserved [.x5] u (hD.res.toState u) := SymState.regsPreserved rfl u _
  have dM : ∀ a, (hD.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have d5 : (hD.res.toState u).getReg .x5 = 0#64 := by
    change u.getMem (u.getReg .x27 + 144#64) = _
    rw [u27, ubA, cM, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega))]; exact hw
  generalize hD.res.toState u = v at *
  have v27 := (dR .x27 (by decide)).trans u27
  have sE : Steps Sign.image v 2 2 _ := uh_steps 14 2 hE (by decide) v dP (by simp only [Result.obligs, hE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v27]; decide)
  have eP : (hE.res.toState v).pc = uhP 16 := by simp only [Result.toState_pc, hE.res, E.eval] <;> decide
  have eR : RegsPreserved [.x6] v (hE.res.toState v) := SymState.regsPreserved rfl v _
  have eM : ∀ a, (hE.res.toState v).getMem a = if a = BitVec.ofNat 64 (UB + 144) then 1#64 else v.getMem a := fun a => by rw [← ubA, ← v27]; rfl
  generalize hE.res.toState v = w at *
  have k : ∀ x, x < 2 ^ 64 → F ≤ x → w.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := fun x h0 h1 => by
    rw [eM, if_neg (ofN_ne h0 (by omega) (by omega)), dM, cM, if_neg (ofN_ne h0 (by omega) (by omega)), if_neg (ofN_ne h0 (by omega) (by omega))]
  have w2 : w.getReg .x2 + 104#64 = BitVec.ofNat 64 (F + 104) := by rw [eR _ (by decide), dR _ (by decide), cR, h2]; exact (BitVec.ofNat_add ..).symm
  have f1 : w.getMem (w.getReg .x2 + 104#64) = BitVec.ofNat 64 tb := by rw [w2, k _ (by omega) (by omega), hm]
  have f0 : accessValid (w.getReg .x2 + 104#64) 8 = true := by rw [w2]; exact av (by omega) (by omega)
  have t1 : BitVec.ofNat 64 tb + 8#64 = BitVec.ofNat 64 (tb + 8) := (BitVec.ofNat_add ..).symm
  have t2 : BitVec.ofNat 64 tb + 16#64 = BitVec.ofNat 64 (tb + 16) := (BitVec.ofNat_add ..).symm
  refine ⟨_, ((sC.trans sD).trans sE).trans (uh_steps 16 4 hQ (by decide) w eP ?_), ?_, f1, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
  · simp only [Result.obligs, hQ.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, f0, f1, t1, t2, av (n := tb + 8) (by omega) (by omega), av (n := tb + 16) (by omega) (by omega), and_true]
  · simp only [Result.toState_pc, hQ.res, E.eval, BinOp.eval, CmpOp.eval, eR .x5 (by decide), d5] <;> decide
  · change w.getMem (w.getMem (w.getReg .x2 + 104#64) + 8#64) = _; rw [f1, t1, k _ (by omega) (by omega)]
  · change w.getMem (w.getMem (w.getReg .x2 + 104#64) + 16#64) = _; rw [f1, t2, k _ (by omega) (by omega)]
  · refine (SymState.regsPreserved (clob := [.x9, .x21, .x23]) rfl w _ r (fun h => hr (by revert h; cases r <;> decide))).trans ?_
    rw [eR r (fun h => hr (by revert h; cases r <;> decide)), dR r (fun h => hr (by revert h; cases r <;> decide)), cR]
  · rw [← cM a, ← dM a, ← eM a]; exact SymState.memEq_of_nil rfl w _ a

/-- The last jump of `u_hit`. -/
theorem hG_run (s : MachineState) (hpc : s.pc = uhP 20) : ∃ t, Steps Sign.image s 1 1 t ∧ t.pc = ad Sign.PC_CODE_ms_search 69 ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, uh_steps 20 1 hG (by decide) s hpc (by simp [Result.obligs, hG.res, Oblig.all]), by simp only [Result.toState_pc, hG.res, E.eval] <;> decide,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩


end Alias29.Images.FieldTree.Sr.UO

