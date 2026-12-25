import Alias29JointRowsRun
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
variable {U : Up} {F EB N x A B : Nat} {P : Nat → Node} {v : Node}
/-! ### `u_hit` in the second phase -/

/-- `u_hit` from the stores to its branch, in the second phase (`hC_run` with state 3). -/
theorem hS_run (s : MachineState) (hpc : s.pc = uhP 11) (H F tb : Nat) (h19 : s.getReg .x19 = BitVec.ofNat 64 H) (hH : H % 8 = 0 ∧ UB + 152 ≤ H) (hH2 : H + 128 ≤ F) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hF8 : F % 8 = 0) (ht : tb % 8 = 0 ∧ tb + 24 ≤ 2 ^ 24) (hFt : F + 144 ≤ tb) (hw : ub s 144 = 3#64)
    (hm : s.getMem (BitVec.ofNat 64 (F + 104)) = BitVec.ofNat 64 tb) :
    ∃ t, Steps Sign.image s 9 9 t ∧ t.pc = uhP 21 ∧ t.getReg .x9 = BitVec.ofNat 64 tb ∧ t.getReg .x21 = s.getMem (BitVec.ofNat 64 (tb + 8)) ∧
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
  have d5 : (hD.res.toState u).getReg .x5 = 3#64 := by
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

/-- Back to `ms_pick`: s2 and s6 again. -/
theorem hU_run (s : MachineState) (hpc : s.pc = uhP 21) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) : ∃ t, Steps Sign.image s 3 3 t ∧ t.pc = ad Sign.PC_CODE_ms_search 82 ∧ t.getReg .x18 = ub s 176 ∧
    t.getReg .x22 = BitVec.ofNat 64 0x110000 ∧ RegsPreserved [.x18, .x22] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, uh_steps 21 3 hU (by decide) s hpc ?_, by simp only [Result.toState_pc, hU.res, E.eval] <;> decide, ?_, by simp only [Result.toState_getReg, hU.res, RegFile.get, E.eval] <;> decide,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, hU.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h27]; decide
  · change s.getMem (s.getReg .x27 + 176#64) = _; rw [h27, ubA]

/-! ### Start -/

/-- Half-steps of the root, then `ms_kids` for both bases. -/
theorem bA_run (s : MachineState) (hpc : s.pc = u2P 0) (st : Nat) (hst : st < 2 ^ 17) (h22 : s.getReg .x22 = BitVec.ofNat 64 0x110000) (hm : s.getMem (BitVec.ofNat 64 (Tab.sa 1 + 8)) = BitVec.ofNat 64 st) :
    ∃ t, Steps Sign.image s 9 9 t ∧ t.pc = ad Sign.PC_CODE_ms_search 366 ∧ t.getReg .x1 = u2P 9 ∧ t.getReg .x27 = BitVec.ofNat 64 UB ∧ t.getReg .x24 = BitVec.ofNat 64 ((st + 1) / 2) ∧
      t.getReg .x22 = BitVec.ofNat 64 (st / 2) ∧ t.getReg .x10 = BitVec.ofNat 64 (2 ^ 64 - 1) ∧ t.getReg .x11 = BitVec.ofNat 64 (2 ^ 64 - 1) ∧
      RegsPreserved [.x1, .x5, .x10, .x11, .x22, .x24, .x27] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : s.getMem (s.getReg .x22 + 40#64) = BitVec.ofNat 64 st := by rw [h22, show BitVec.ofNat 64 0x110000 + 40#64 = BitVec.ofNat 64 (Tab.sa 1 + 8) by decide, hm]
  have sh1 : ∀ x, x < 2 ^ 18 → BitVec.ofNat 64 x >>> 1 = BitVec.ofNat 64 (x / 2) := fun x hx => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  refine ⟨_, u2_steps 0 9 bA (by decide) s hpc ?_, by simp only [Result.toState_pc, bA.res, E.eval] <;> decide, by simp only [Result.toState_getReg, bA.res, RegFile.get, E.eval] <;> decide,
    by simp only [Result.toState_getReg, bA.res, RegFile.get, E.eval] <;> decide, ?_, ?_, by simp only [Result.toState_getReg, bA.res, RegFile.get, E.eval] <;> decide,
    by simp only [Result.toState_getReg, bA.res, RegFile.get, E.eval] <;> decide, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, bA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h22]; decide
  · change (s.getMem (s.getReg .x22 + 40#64) + 1#64) >>> 1 = _
    rw [e, show BitVec.ofNat 64 st + 1#64 = BitVec.ofNat 64 (st + 1) from (BitVec.ofNat_add ..).symm, sh1 _ (by omega)]
  · change s.getMem (s.getReg .x22 + 40#64) >>> 1 = _
    rw [e, sh1 _ (by omega)]

/-- Bases, mask and bucket table to the block. -/
theorem bB_run (s : MachineState) (hpc : s.pc = u2P 9) (tb : Nat) (w3 w5 w7 : Word) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (h9 : s.getReg .x9 = BitVec.ofNat 64 tb)
    (ht : tb % 8 = 0 ∧ UB + 184 ≤ tb ∧ tb + 128 ≤ 2 ^ 24) (m3 : s.getMem (BitVec.ofNat 64 (tb + 88)) = w3) (m5 : s.getMem (BitVec.ofNat 64 (tb + 104)) = w5) (m7 : s.getMem (BitVec.ofNat 64 (tb + 120)) = w7) :
    ∃ t, Steps Sign.image s 10 10 t ∧ t.pc = u2P 19 ∧ t.getReg .x25 = s.getReg .x11 ∧ t.getReg .x6 = w5 ∧ t.getReg .x7 = w7 ∧ RegsPreserved [.x5, .x6, .x7, .x25] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (UB + 168) then BinOp.sll.eval 3#64 w5 + w7 else if a = BitVec.ofNat 64 (UB + 160) then w3 else if a = BitVec.ofNat 64 (UB + 152) then s.getReg .x10 else s.getMem a := by
  have hB' : UB = 0x4900 := rfl
  have tA : ∀ k, BitVec.ofNat 64 tb + BitVec.ofNat 64 k = BitVec.ofNat 64 (tb + k) := fun k => (BitVec.ofNat_add ..).symm
  have s1 : Steps Sign.image s 2 2 _ := u2_steps 9 2 bB (by decide) s hpc (by simp only [Result.obligs, bB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h27]; decide)
  have p1 : (bB.res.toState s).pc = u2P 11 := by simp only [Result.toState_pc, bB.res, E.eval] <;> decide
  have a25 : (bB.res.toState s).getReg .x25 = s.getReg .x11 := by simp only [Result.toState_getReg, bB.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
  have r1 : RegsPreserved [.x25] s (bB.res.toState s) := SymState.regsPreserved rfl s _
  have M1 : ∀ a, (bB.res.toState s).getMem a = if a = BitVec.ofNat 64 (UB + 152) then s.getReg .x10 else s.getMem a := fun a => by rw [← ubA, ← h27]; rfl
  generalize bB.res.toState s = u at *
  have u27 := (r1 .x27 (by decide)).trans h27
  have u9 := (r1 .x9 (by decide)).trans h9
  have c1 : u.getReg .x9 + 88#64 = BitVec.ofNat 64 (tb + 88) := by rw [u9]; exact tA 88
  have s2 : Steps Sign.image u 2 2 _ := u2_steps 11 2 bC (by decide) u p1 (by
    have a0 : accessValid (u.getReg .x9 + 88#64) 8 = true := by rw [c1]; exact av (by omega) (by omega)
    have a1 : accessValid (u.getReg .x27 + 160#64) 8 = true := by rw [u27]; decide
    exact ⟨a1, a0⟩)
  have p2 : (bC.res.toState u).pc = u2P 13 := by simp only [Result.toState_pc, bC.res, E.eval] <;> decide
  have r2 : RegsPreserved [.x5] u (bC.res.toState u) := SymState.regsPreserved rfl u _
  have M2 : ∀ a, (bC.res.toState u).getMem a = if a = BitVec.ofNat 64 (UB + 160) then w3 else u.getMem a := fun a => by
    have : u.getMem (u.getReg .x9 + 88#64) = w3 := by rw [c1, M1, if_neg (ofN_ne (by omega) (by omega) (by omega)), m3]
    rw [← ubA, ← u27, ← this]; rfl
  generalize bC.res.toState u = v at *
  have v27 := (r2 .x27 (by decide)).trans u27
  have v9 := (r2 .x9 (by decide)).trans u9
  have c5 : v.getReg .x9 + 104#64 = BitVec.ofNat 64 (tb + 104) := by rw [v9]; exact tA 104
  have c7 : v.getReg .x9 + 120#64 = BitVec.ofNat 64 (tb + 120) := by rw [v9]; exact tA 120
  have l5 : v.getMem (v.getReg .x9 + 104#64) = w5 := by rw [c5, M2, if_neg (ofN_ne (by omega) (by omega) (by omega)), M1, if_neg (ofN_ne (by omega) (by omega) (by omega)), m5]
  have l7 : v.getMem (v.getReg .x9 + 120#64) = w7 := by rw [c7, M2, if_neg (ofN_ne (by omega) (by omega) (by omega)), M1, if_neg (ofN_ne (by omega) (by omega) (by omega)), m7]
  have r3 : RegsPreserved [.x5, .x6, .x7] v (bD.res.toState v) := SymState.regsPreserved rfl v _
  refine ⟨_, (s1.trans s2).trans (u2_steps 13 6 bD (by decide) v p2 ?_), by simp only [Result.toState_pc, bD.res, E.eval] <;> decide, by rw [r3 _ (by decide), r2 _ (by decide), a25], l5, l7,
    fun r hr => ?_, fun a => ?_⟩
  · have a0 : accessValid (v.getReg .x9 + 104#64) 8 = true := by rw [c5]; exact av (by omega) (by omega)
    have a1 : accessValid (v.getReg .x9 + 120#64) 8 = true := by rw [c7]; exact av (by omega) (by omega)
    have a2 : accessValid (v.getReg .x27 + 168#64) 8 = true := by rw [v27]; decide
    exact ⟨a2, a1, a0⟩
  · rw [r3.mono (c₂ := [.x5, .x6, .x7, .x25]) (by decide) r hr, r2.mono (c₂ := [.x5, .x6, .x7, .x25]) (by decide) r hr, r1.mono (c₂ := [.x5, .x6, .x7, .x25]) (by decide) r hr]
  · rw [← M1 a, ← M2 a, ← ubA 168, ← v27, ← l5, ← l7]; rfl

/-- Words 19 to 27: s2 is saved, then it gets the first usable left entry. -/
theorem bE_run (s : MachineState) (A M : Nat) (L : List Nat) (hpc : s.pc = u2P 19) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (hA : BinOp.sll.eval 2#64 (s.getReg .x6) + s.getReg .x7 = BitVec.ofNat 64 A)
    (h8 : A % 8 = 0) (h0 : UB + 184 ≤ A) (h1 : A + 8 ≤ 2 ^ 24) (hm : s.getMem (BitVec.ofNat 64 A) = BitVec.ofNat 64 (hd1 L + 2 ^ 32 * hd1 L.reverse)) (hL : ∀ x ∈ L, x < M) (hM : M < 2 ^ 16) :
    ∃ t, Steps Sign.image s 7 7 t ∧ t.pc = u2P 26 ∧ t.getReg .x18 = BitVec.ofNat 64 (hd1 L) ∧ RegsPreserved [.x5, .x18] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (UB + 136) then BitVec.ofNat 64 (UB + 32) else if a = BitVec.ofNat 64 (UB + 176) then s.getReg .x18 else s.getMem a := by
  have hB' : UB = 0x4900 := rfl
  have s1 : Steps Sign.image s 4 4 _ := u2_steps 19 4 bE (by decide) s hpc (by simp only [Result.obligs, bE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h27]; decide)
  have p1 : (bE.res.toState s).pc = u2P 23 := by simp only [Result.toState_pc, bE.res, E.eval] <;> decide
  have a5 : (bE.res.toState s).getReg .x5 = BitVec.ofNat 64 A := hA
  have r1 : RegsPreserved [.x5] s (bE.res.toState s) := SymState.regsPreserved rfl s _
  have M1 : ∀ a, (bE.res.toState s).getMem a = if a = BitVec.ofNat 64 (UB + 176) then s.getReg .x18 else s.getMem a := fun a => by rw [← ubA, ← h27]; rfl
  generalize bE.res.toState s = u at *
  have u27 := (r1 .x27 (by decide)).trans h27
  have l : u.getMem (u.getReg .x5) = BitVec.ofNat 64 (hd1 L + 2 ^ 32 * hd1 L.reverse) := by rw [a5, M1, if_neg (ofN_ne (by omega) (by omega) (by omega)), hm]
  refine ⟨_, s1.trans (u2_steps 23 3 bF (by decide) u p1 ?_), by simp only [Result.toState_pc, bF.res, E.eval] <;> decide, ?_, fun r hr => ?_, fun a => ?_⟩
  · have a0 : accessValid (u.getReg .x5 + 0#64) 4 = true := by rw [a5, BitVec.add_zero]; exact av4 (by omega) (by omega)
    have al : (u.getReg .x5).toNat % 8 = 0 := by rw [a5, bv_ofNat_toNat_of_lt (by omega)]; omega
    have a1 : accessValid (u.getReg .x27 + 136#64) 8 = true := by rw [u27]; decide
    exact ⟨a1, al, a0⟩
  · have : (bF.res.toState u).getReg .x18 = (extractWord32 (u.getMem (u.getReg .x5 + 0#64)) 0).zeroExtend 64 := by
      simp only [Result.toState_getReg, bF.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero] <;> rfl
    rw [this, lwu0, BitVec.add_zero, l, lo32u hL hM]
  · exact (SymState.regsPreserved (clob := [.x5, .x18]) rfl u _ r hr).trans (r1.mono (c₂ := [.x5, .x18]) (by decide) r hr)
  · rw [← M1 a, ← ubA 136, ← ubA 32, ← u27]; rfl

theorem bG_run (s : MachineState) (hpc : s.pc = u2P 26) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) : ∃ t, Steps Sign.image s 2 2 t ∧ t.pc = Sign.PC_CODE_sg_mt_pad ∧ t.getReg .x1 = u2P 28 ∧ t.getReg .x26 = ub s 112 ∧
    RegsPreserved [.x1, .x26] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, u2_steps 26 2 bG (by decide) s hpc ?_, by simp only [Result.toState_pc, bG.res, E.eval] <;> decide, by simp only [Result.toState_getReg, bG.res, RegFile.get, E.eval] <;> decide, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, bG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h27]; decide
  · change s.getMem (s.getReg .x27 + 112#64) = _; rw [h27, ubA]

/-! ### Frames -/

/-- A word that the second phase does not write. -/
theorem out2 {T : Tab} {U : Up} (g : GU T U) {s t : MachineState} (h : MemEqOutside (u2R T) s t) (a : Nat)
    (ha : UB ≤ a ∧ a < UB + 16 ∨ UB + 48 ≤ a ∧ a < UB + 64 ∨ UB + 96 ≤ a ∧ a < UB + 120 ∨ T.hp + 128 ≤ a ∧ a < MS_TAB_END ∨ T.F ≤ a ∧ a < T.F + 136 ∨ T.F + 144 ≤ a ∧ a < 2 ^ 64) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  have hB : UB = 0x4900 := rfl
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h4 := g.hp
  refine h _ ?_
  rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [u2R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega

theorem env2 {T : Tab} {U : Up} (g : GU T U) {s t : MachineState} (h : MemEqOutside (u2R T) s t) (e : Env T s) (hr : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x22], t.getReg r = s.getReg r)
    (h21 : t.getReg .x21 = s.getMem (BitVec.ofNat 64 (T.tb + 8))) (h23 : t.getReg .x23 = s.getMem (BitVec.ofNat 64 (T.tb + 16))) : Env T t := by
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h4 := g.hp; have h5 := g.tb
  refine ⟨(hr _ (by decide)).trans e.sp, (hr _ (by decide)).trans e.s2, (hr _ (by decide)).trans e.s3, (hr _ (by decide)).trans e.s4, ?_, (hr _ (by decide)).trans e.s6, ?_, fun d hd k hk => ?_, fun i i1 i2 => ?_⟩
  · rw [h21, ← g.tu.r1]; exact e.tab 0 (by decide) 1 (by decide)
  · rw [h23, ← g.tu.r2]; exact e.tab 0 (by decide) 2 (by decide)
  · exact (out2 g h _ (by omega)).trans (e.tab d hd k hk)
  · have key : ∀ x < 64, t.getMem (BitVec.ofNat 64 (T.hp + 64 * i + x)) = s.getMem (BitVec.ofNat 64 (T.hp + 64 * i + x)) := fun x hx => out2 g h _ (by omega)
    obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := e.inp i i1 i2
    have e8 : ∀ x, BitVec.ofNat 64 x + 8#64 = BitVec.ofNat 64 (x + 8) := fun x => ad8 x 8
    have e16 : ∀ x, BitVec.ofNat 64 x + 16#64 = BitVec.ofNat 64 (x + 16) := fun x => ad8 x 16
    rw [e8] at a1 b1; rw [e16] at a2 b2
    refine ⟨⟨(key 0 (by omega)).trans a0, ?_, ?_⟩, (key 32 (by omega)).trans b0, ?_, ?_⟩
    · rw [e8]; exact (key 8 (by omega)).trans a1
    · rw [e16]; exact (key 16 (by omega)).trans a2
    · rw [e8]; exact (key 40 (by omega)).trans b1
    · rw [e16]; exact (key 48 (by omega)).trans b2

/-- The start writes only five words of the block. -/
theorem fix2 {U : Up} (hU : UpOK U) (hm' : 0x200000 ≤ U.m) {s t : MachineState} (h : ∀ a, a < 2 ^ 64 → (a < UB + 136 ∨ UB + 184 ≤ a) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) (fx : UFix U s) : UFix U t := by
  have hB : UB = 0x4900 := rfl
  have hR := roLo; have hy := hU.y; have hmm := hU.m
  refine ⟨(h _ (by omega) (by omega)).trans fx.hd, (h _ (by omega) (by omega)).trans fx.tree, (h _ (by omega) (by omega)).trans fx.z6, (h _ (by omega) (by omega)).trans fx.z7,
    (h _ (by omega) (by omega)).trans fx.cr, (h _ (by omega) (by omega)).trans fx.m, ?_, ?_⟩
  · intro i hi
    rw [← fx.mt i hi, ← BitVec.ofNat_add]; exact h _ (by omega) (by omega)
  · intro r hr x hx
    have h1 : dpA U.y ≤ 0x40000 ∧ 0x10000 ≤ dpA U.y := by unfold dpA; split <;> decide
    have h2 := (numU hy.2).2.2.2.2.2.2.2.2
    rw [← fx.dp r hr x hx]; exact h _ (by omega) (by omega)

theorem u2L_sub {T : Tab} {s t : MachineState} (h : MemEqOutside (u2L T.F) s t) : MemEqOutside (u2R T) s t := fun x hx => h x (by
  simp only [u2R, u2L, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx ⊢; omega)

/-! ### The whole second phase -/

/-- Registers of the second phase. -/
def u2Clob : List Reg := .x9 :: .x18 :: .x22 :: .x23 :: .x24 :: .x25 :: .x27 :: luClob

theorem start2 {T : Tab} {U : Up} (g : GU T U) {β n j st : Nat} {l r : PSt} {ul ur : List Nat} {s : MachineState} (hpc : s.pc = u2P 0)
    (h4 : 4 ≤ T.tip0) (e : Env T s) (hA : AtN T s 1) (W : TwoAt T β st l r ul ur s) (fx : UFix U s) (hn : ub s 112 = BitVec.ofNat 64 n) (hj : ub s 120 = BitVec.ofNat 64 j) :
    N2 T β l r ur ∧ ∃ t ks cs, ks ≤ 61 ∧ cs ≤ 61 ∧ Steps Sign.image s ks cs t ∧ t.pc = u2P 28 ∧ X2 T U β st l r ur ul n j t ∧ ub t 176 = T.x2 ∧ RegsPreserved u2Clob s t ∧
      ∀ a, a < 2 ^ 64 → (a < UB + 136 ∨ UB + 144 ≤ a ∧ a < UB + 152 ∨ UB + 184 ≤ a) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  have hB : UB = 0x4900 := rfl
  have hs : Tab.sa 1 = 0x110020 := rfl
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h5 := g.tb; have hE := tabE
  have hTE : MS_TAB_END ≤ 2 ^ 24 := by decide
  have hTE' : MS_TAB_END = srTabHi := rfl
  have n2 : T.Nd 2 := ⟨by omega, by omega⟩
  have n3 : T.Nd 3 := ⟨by omega, by omega⟩
  have l2 : Nat.log2 2 = 1 := by decide
  have l3 : Nat.log2 3 = 1 := by decide
  have e2 := g.ok.eb 2 n2; have e3 := g.ok.eb 3 n3; have c2 := g.ok.cap 2 n2; have c3 := g.ok.cap 3 n3
  have t2 := g.ok.bt 2 n2; have u2 := g.ok.ub 2 n2; have u3 := g.ok.ub 3 n3; have s5 := g.ok.sh 2 n2
  rw [l2] at t2 u2 s5; rw [l3] at u3
  rw [if_pos (by omega), W.bt.1] at t2
  have rl := W.roomL; have rr := W.roomR
  have p := Nat.two_pow_pos β
  have b3 := W.bt.2; have b2 := W.bt.1
  rw [b3] at u3; rw [b2] at u2
  have G : N2 T β l r ur := ⟨t2.1, by omega, by omega, by omega, W.urL⟩
  refine ⟨G, ?_⟩
  have row1 : T.row 1 = T.tb := by unfold Tab.row; rw [show Nat.log2 1 = 0 by decide]; rfl
  have tw : ∀ k < 8, s.getMem (BitVec.ofNat 64 (T.tb + 64 + 8 * k)) = T.w 1 k := fun k hk => e.tab 1 (by decide) k hk
  obtain ⟨a, sa, pa, a1, a27, a24, a22, a10, a11, ra, ma⟩ := bA_run s hpc st W.st e.s6 W.half
  have kr : ∀ k < 8, a.getMem (BitVec.ofNat 64 (T.row (2 * 1 + 0) + 8 * k)) = T.w (2 * 1 + 0).log2 k := fun k hk => (ma _).trans (rowW g.ok e n2 hk)
  obtain ⟨d, ⟨kd, cd, hkd, hcd, sd⟩, d10, d11, pd, rd, md⟩ := kids_core srAtU g.ok pa le_rfl (by omega) (kr 0 (by omega)) (kr 1 (by omega)) ⟨(ra _ (by decide)).trans hA.1, (ra _ (by decide)).trans hA.2⟩ a10 a11
  rw [a1, show u2P 9 &&& ~~~1#64 = u2P 9 by decide] at pd
  have base : ∀ E, BitVec.ofNat 64 (E + 24 * (2 ^ 64 - 1)) + 24#64 = BitVec.ofNat 64 E := fun E => by
    rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 (24 * (2 ^ 64 - 1)) + 24#64 = 0#64 by decide, BitVec.add_zero]
  have msd : ∀ y, d.getMem y = s.getMem y := fun y => (md y).trans (ma y)
  obtain ⟨f, sf, pf, f25, f6, f7, rf, mf⟩ := bB_run d pd T.tb (T.w 1 3) (T.w 1 5) (T.w 1 7) ((rd _ (by decide)).trans a27) (by rw [rd _ (by decide), ra _ (by decide), hA.2, row1]) (by omega)
    ((msd _).trans (tw 3 (by omega))) ((msd _).trans (tw 5 (by omega))) ((msd _).trans (tw 7 (by omega)))
  have kf : ∀ y, y < 2 ^ 64 → (y < UB + 152 ∨ UB + 176 ≤ y) → f.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y y0 y1 => by
    rw [mf, if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), msd]
  have sh : ∀ x : Word, BinOp.sll.eval x (T.w 1 5) = x <<< (T.w 1 5).toNat := fun x => by simp only [BinOp.eval, Nat.mod_eq_of_lt s5]
  obtain ⟨m, sm, pm, m18, rm, mm⟩ := bE_run f (T.ub 2) l.es.length ul pf (by rw [rf _ (by decide), rd _ (by decide), a27]) (by rw [f6, f7, sh]; exact u2.1) u2.2.1 (by omega) (by omega)
    ((kf _ (by omega) (by omega)).trans W.hdU) W.ulL (by omega)
  obtain ⟨q, sq, pq, q1, q26, rq, mq⟩ := bG_run m pm (by rw [rm _ (by decide), rf _ (by decide), rd _ (by decide), a27])
  have kq : ∀ y, y < 2 ^ 64 → (y < UB + 136 ∨ UB + 144 ≤ y ∧ y < UB + 152 ∨ UB + 184 ≤ y) → q.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y y0 y1 => by
    rw [mq, mm, if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), kf y y0 (by omega)]
  have fxq : UFix U q := fix2 g.up (by omega) (fun y y0 y1 => kq y y0 (by omega)) fx
  have q136 : ub q 136 = BitVec.ofNat 64 (UB + 32) := by rw [ub, mq, mm, if_pos rfl]
  have q27 : q.getReg .x27 = BitVec.ofNat 64 UB := by rw [rq _ (by decide), rm _ (by decide), rf _ (by decide), rd _ (by decide), a27]
  obtain ⟨t, st', pt, oc, rt, mt⟩ := const_run q pq U (UB + 32) g.up q27 fxq q136
  rw [q1, show u2P 28 &&& ~~~1#64 = u2P 28 by decide] at pt
  have kt := fun y y0 y1 => (mt (BitVec.ofNat 64 y)).trans (kq y y0 y1)
  have mid : ∀ y, y < 2 ^ 64 → y ≠ UB + 136 → y ≠ UB + 176 → t.getMem (BitVec.ofNat 64 y) = f.getMem (BitVec.ofNat 64 y) := fun y y0 y1 y2 => by
    rw [mt, mq, mm, if_neg (ofN_ne y0 (by omega) y1), if_neg (ofN_ne y0 (by omega) y2)]
  refine ⟨t, _, _, ?_, ?_, ((((sa.trans sd).trans sf).trans sm).trans sq).trans st', pt, ?_, ?_, ?_, kt⟩
  · omega
  · omega
  · refine ⟨fix2 g.up (by omega) (fun y y0 y1 => kt y y0 (by omega)) fx, oc, ?_, ?_, ?_, ?_, ?_, ?_, (kt _ (by omega) (by omega)).trans hj, (mt _).trans q136, ?_, ?_, ?_,
      Chain.frameZ (n := l.es.length) (fun y hy => kt _ (by omega) (by omega)) ul W.ulL W.chU, fun x hx => ?_, fun x hx => ?_, fun z hz => ?_⟩
    · rw [rt _ (by decide), rq _ (by decide), rm _ (by decide), rf _ (by decide), rd _ (by decide), ra _ (by decide), e.sp]
    · rw [rt _ (by decide), rq _ (by decide), rm _ (by decide), f25, d11]; exact base _
    · rw [rt _ (by decide), rq _ (by decide), m18]
    · rw [rt _ (by decide), rq _ (by decide), rm _ (by decide), rf _ (by decide), rd _ (by decide), a24]
    · rw [rt _ (by decide), rq _ (by decide), rm _ (by decide), rf _ (by decide), rd _ (by decide), a22]
    · rw [rt _ (by decide), q26, ub, ← mq, kq _ (by omega) (by omega)]; exact hn
    · rw [ub, mid _ (by omega) (by omega) (by omega), mf, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl, d10]; exact base _
    · rw [ub, mid _ (by omega) (by omega) (by omega), mf, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]; exact t2.2.2
    · rw [ub, mid _ (by omega) (by omega) (by omega), mf, if_pos rfl, sh]; exact u3.1
    · have v := (W.entL x hx).1
      exact ⟨(kt _ (by omega) (by omega)).trans v.1, (kt _ (by omega) (by omega)).trans v.2.1, v.2.2⟩
    · have v := (W.entR x hx).1
      exact ⟨(kt _ (by omega) (by omega)).trans v.1, (kt _ (by omega) (by omega)).trans v.2.1, v.2.2⟩
    · have v := W.bkU z (by rw [b3]; exact hz)
      rw [b3] at v
      exact ⟨(kt _ (by omega) (by omega)).trans v.1, Chain.frameZ (n := r.es.length) (fun y hy => kt _ (by omega) (by omega)) _ (fun y hy => W.urL y (List.mem_of_mem_filter hy)) v.2⟩
  · rw [ub, mt, mq, mm, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl, rf _ (by decide), rd _ (by decide), ra _ (by decide), e.s2]
  · intro x hx
    rw [rt x (fun h => hx (by revert h; cases x <;> decide)), rq x (fun h => hx (by revert h; cases x <;> decide)), rm x (fun h => hx (by revert h; cases x <;> decide)),
      rf x (fun h => hx (by revert h; cases x <;> decide)), rd x (fun h => hx (by revert h; cases x <;> decide)), ra x (fun h => hx (by revert h; cases x <;> decide))]

theorem u2_all : ∀ r, r ∉ allClob → r ∉ u2Clob := by intro r; cases r <;> decide

theorem bud8 (R o n J : Nat) : 61 + (30 * R + 10 * o + 60 * n + 1 + J + 82) ≤ 160 + 30 * R + 10 * o + J + 60 * n := by omega

/-- **The second phase.** -/
theorem u2Spec : U2Spec Sign.image Sign.PC_CODE_ms_search Sign.PC_CODE_u2_root ufP := by
  intro s T U c β N k n j st tl tr l r ul ur hpc hT hT' hF hU h4 f1 f2 f3 f4 hc e hA W fx hn hj hw hb hn1 hn2 hj2
  have g : GU T U := ⟨hT, hT', hU, f1, f2, f3, f4⟩
  have hB : UB = 0x4900 := rfl
  have h1 := g.nums; have hE := tabE
  obtain ⟨G, u, ku, cu, hku, hcu, su, pu, X, u176, ru, mu⟩ := start2 g (hpc.trans (by decide)) h4 e hA W fx hn hj
  have key := rows_run g G W.st hc ul n j u pu X W.ulL hn1 hn2 hj2
  have hC : u2C β st l r ul ur j = 160 + 30 * ul.length + 10 * oldN st (pairsP β l r ul ur) + 13800 * (j + 1) := rfl
  rw [hC]
  generalize hJ : 13800 * (j + 1) = J at key ⊢
  rw [← bind_pure (offP c (accU (skipOK U.y) U.y U.cr) k l r _ n j)]
  refine Amt.mono (Amt.steps (k1 := 61) (K := 30 * ul.length + 10 * oldN st (pairsP β l r ul ur) + 60 * n + 1 + J + 82) su hku hcu (Amt.bind key (Nat.le_add_right _ _) ?_)) (bud8 ..) (fun _ _ _ _ _ h => h)
  rintro t y κ m hκ ⟨rt, mt, m1, m2, H⟩
  rw [hJ] at m2
  have msu : MemEqOutside (u2R T) s u := fun x hx => by
    have := mu x.toNat x.isLt (by simp only [u2R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx; omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have mst : MemEqOutside (u2R T) s t := fun x hx => (u2L_sub mt x hx).trans (msu x hx)
  have rst : RegsPreserved u2Clob s t := fun x hx => (rt x (fun h => hx (by revert h; cases x <;> decide))).trans (ru x hx)
  have t2 : t.getReg .x2 = BitVec.ofNat 64 T.F := (rst _ (by decide)).trans e.sp
  rcases y with (_ | ⟨p, a⟩) | ⟨n', j'⟩
  · exact Amt.pure ⟨fun x hx => rst x (u2_all x hx), mst, t2, by omega, by omega, H⟩
  · obtain ⟨pt, q1, q2, t21, vl, vr, t128, ds, d1, d2, d3⟩ := H
    have t27 : t.getReg .x27 = BitVec.ofNat 64 UB := (rt _ (by decide)).trans X.oc.s11
    have e2 := G.er
    have ot := u2L_out g mt
    have tw : ub t 144 = 3#64 := (ot _ (by omega)).trans ((mu _ (by omega) (by omega)).trans hw)
    have tF := (out2 g mst (T.F + 104) (by omega)).trans hb
    obtain ⟨v, kv, cv, hkv, hcv, sv, pv, v6, v5, rv, mv⟩ := hA_run t pt (T.eb 3) p.2 p.1 1 (by omega) (by rw [rt _ (by decide)]; exact X.s9) t21 t27 t128 ((ot _ (by omega)).trans X.pt)
    have v6 : v.getReg .x6 = BitVec.ofNat 64 p.1 := v6
    have v5 : v.getReg .x5 = BitVec.ofNat 64 p.2 := v5
    obtain ⟨w, sw, pw, w9, w21, w23, rw', mw⟩ := hS_run v pv T.hp T.F T.tb (by rw [rv _ (by decide), rst _ (by decide), e.s3]) (by omega) (by omega) ((rv _ (by decide)).trans t27) ((rv _ (by decide)).trans t2) h1.1
      (by omega) (by omega) ((mv _).trans tw) ((mv _).trans tF)
    rw [v5, v6] at mw
    obtain ⟨z, sz, pz, z18, z22, rz, mz⟩ := hU_run w pw (by rw [rw' _ (by decide), rv _ (by decide), t27])
    have kz : ∀ x, x < 2 ^ 64 → x ≠ UB + 144 → x ≠ T.hp + 120 → x ≠ T.hp + 88 → z.getMem (BitVec.ofNat 64 x) = t.getMem (BitVec.ofNat 64 x) := fun x x0 x1 x2 x3 => by
      rw [mz, mw, if_neg (ofN_ne x0 (by omega) x1), if_neg (ofN_ne x0 (by omega) x2), if_neg (ofN_ne x0 (by omega) x3), mv]
    have msz : MemEqOutside (u2R T) s z := fun x hx => by
      rw [mz, mw, if_neg, if_neg, if_neg, mv, mst x hx] <;>
        (simp only [u2R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; omega)
    have rsz : RegsPreserved u2Clob s z := fun x hx => by
      rw [rz x (fun h => hx (by revert h; cases x <;> decide)), rw' x (fun h => hx (by revert h; cases x <;> decide)), rv x (fun h => hx (by revert h; cases x <;> decide)), rst x hx]
    have z18' : z.getReg .x18 = s.getReg .x18 := by
      rw [z18, e.s2, ub, ← mz, kz _ (by omega) (by omega) (by omega) (by omega), ot _ (by omega)]; exact u176
    have ez : Env T z := env2 g msz e (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact rsz _ (by decide)
        · exact z18'
        · exact rsz _ (by decide)
        · exact rsz _ (by decide)
        · rw [z22, e.s6])
      (by rw [rz _ (by decide), w21, mv, out2 g mst _ (by omega)]) (by rw [rz _ (by decide), w23, mv, out2 g mst _ (by omega)])
    have fz : ∀ a, (UB ≤ a ∧ a < UB + 16 ∨ UB + 48 ≤ a ∧ a < UB + 64) → z.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha => out2 g msz a (by omega)
    refine (Amt.steps (k1 := 82) (K := 0) ((sv.trans sw).trans sz) (by omega) (by omega) (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    refine ⟨fun x hx => rsz x (u2_all x hx), msz, (rsz _ (by decide)).trans e.sp, by omega, by omega, pz, ez, q1, by rw [ub, mz, mw, if_pos rfl],
      ⟨(fz _ (by omega)).trans fx.hd, (fz _ (by omega)).trans fx.tree, ⟨(kz _ (by omega) (by omega) (by omega) (by omega)).trans vl.1, (kz _ (by omega) (by omega) (by omega) (by omega)).trans vl.2.1, vl.2.2⟩,
        ⟨(kz _ (by omega) (by omega) (by omega) (by omega)).trans vr.1, (kz _ (by omega) (by omega) (by omega) (by omega)).trans vr.2.1, vr.2.2⟩, (fz _ (by omega)).trans fx.z6, (fz _ (by omega)).trans fx.z7⟩,
      (kz _ (by omega) (by omega) (by omega) (by omega)).trans tF, (rz _ (by decide)).trans w9, ?_, ?_, ds, d1, d2, fun i hi => ?_⟩
    · rw [mz, mw, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]
    · rw [mz, mw, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]
    · have hL := (numU g.up.y.2).2.1
      rw [← d3 i hi, show ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0x1260 + 8 * i) from (BitVec.ofNat_add ..).symm]
      exact kz _ (by omega) (by omega) (by omega) (by omega)
  · exact Amt.pure ⟨fun x hx => rst x (u2_all x hx), mst, t2, by omega, by omega, H⟩


end Alias29.Images.FieldTree.Sr.UO

