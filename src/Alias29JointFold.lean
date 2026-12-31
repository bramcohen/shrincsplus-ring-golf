import Alias29JointBlocks
/- Adapted from 2756 Match search routines and S2795 word helpers. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp Startup
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pre (htCarryT)
open Fold (FoldOK)
def FoldOk (image : Image) (b : Word) : Prop :=
  ∀ (s : MachineState) (l : Nat) (ds : List Nat), s.pc = b → l < 4 → s.getReg .x10 = BitVec.ofNat 64 (htL l) → WDigs s ds (htL l) → (∀ c < htL l, ds.getD c 0 < 2 ^ 64) →
    ∃ t k, k ≤ 37 ∧ Steps image s k k t ∧ (t.getReg .x10 = if FoldOK l ds then 3#64 else 0#64) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a
private def foHead : List (BitVec 32) := CODE_fold_ok.take 8
private def foC1a : List (BitVec 32) := (CODE_fold_ok.drop 8).take 2
private def foC1b : List (BitVec 32) := (CODE_fold_ok.drop 10).take 2
private def foC1c : List (BitVec 32) := (CODE_fold_ok.drop 12).take 1
private def foC2a : List (BitVec 32) := (CODE_fold_ok.drop 13).take 2
private def foC2b : List (BitVec 32) := (CODE_fold_ok.drop 15).take 2
private def foC2c : List (BitVec 32) := (CODE_fold_ok.drop 17).take 1
private def foC3a : List (BitVec 32) := (CODE_fold_ok.drop 18).take 2
private def foC3b : List (BitVec 32) := (CODE_fold_ok.drop 20).take 2
private def foC3c : List (BitVec 32) := (CODE_fold_ok.drop 22).take 1
private def foFail : List (BitVec 32) := (CODE_fold_ok.drop 23).take 1
private def foOk : List (BitVec 32) := (CODE_fold_ok.drop 25).take 1
abbrev foHeadS.res : Result := eval% ((symRun {} foHead 0x1000#64 12).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem foHeadS : (symRun {} foHead 0x1000#64 12) = some foHeadS.res := Eq.refl (some foHeadS.res)
#print axioms foHeadS
abbrev foC1aS.res : Result := eval% ((symRun {} foC1a 0x1000#64 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem foC1aS : (symRun {} foC1a 0x1000#64 4) = some foC1aS.res := Eq.refl (some foC1aS.res)
#print axioms foC1aS
abbrev foC1bS.res : Result := eval% ((symRun {} foC1b 0x1000#64 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem foC1bS : (symRun {} foC1b 0x1000#64 4) = some foC1bS.res := Eq.refl (some foC1bS.res)
#print axioms foC1bS
abbrev foC1cS.res : Result := eval% ((symRun {} foC1c 0x1000#64 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem foC1cS : (symRun {} foC1c 0x1000#64 4) = some foC1cS.res := Eq.refl (some foC1cS.res)
#print axioms foC1cS
abbrev foC2aS.res : Result := eval% ((symRun {} foC2a 0x1000#64 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem foC2aS : (symRun {} foC2a 0x1000#64 4) = some foC2aS.res := Eq.refl (some foC2aS.res)
#print axioms foC2aS
abbrev foC2bS.res : Result := eval% ((symRun {} foC2b 0x1000#64 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem foC2bS : (symRun {} foC2b 0x1000#64 4) = some foC2bS.res := Eq.refl (some foC2bS.res)
#print axioms foC2bS
abbrev foC2cS.res : Result := eval% ((symRun {} foC2c 0x1000#64 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem foC2cS : (symRun {} foC2c 0x1000#64 4) = some foC2cS.res := Eq.refl (some foC2cS.res)
#print axioms foC2cS
abbrev foC3aS.res : Result := eval% ((symRun {} foC3a 0x1000#64 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem foC3aS : (symRun {} foC3a 0x1000#64 4) = some foC3aS.res := Eq.refl (some foC3aS.res)
#print axioms foC3aS
abbrev foC3bS.res : Result := eval% ((symRun {} foC3b 0x1000#64 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem foC3bS : (symRun {} foC3b 0x1000#64 4) = some foC3bS.res := Eq.refl (some foC3bS.res)
#print axioms foC3bS
abbrev foC3cS.res : Result := eval% ((symRun {} foC3c 0x1000#64 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem foC3cS : (symRun {} foC3c 0x1000#64 4) = some foC3cS.res := Eq.refl (some foC3cS.res)
#print axioms foC3cS
abbrev foFailS.res : Result := eval% ((symRun {} foFail 0x1000#64 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem foFailS : (symRun {} foFail 0x1000#64 4) = some foFailS.res := Eq.refl (some foFailS.res)
#print axioms foFailS
abbrev foOkS.res : Result := eval% ((symRun {} foOk 0x1000#64 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem foOkS : (symRun {} foOk 0x1000#64 4) = some foOkS.res := Eq.refl (some foOkS.res)
#print axioms foOkS
/-! ### `fold_ok` -/

private theorem foNat (l : Nat) (hl : l < 4) : (htL l = 21 ∧ foldA l = 18 ∧ foldM l = 9 ∧ htW l = 54 ∧ l % 2 = 0) ∨ (htL l = 22 ∧ foldA l = 19 ∧ foldM l = 10 ∧ htW l = 43 ∧ l % 2 = 1) := by
  interval_cases l <;> decide

/-- Return `3` (from `[25]`) or `0` (from `[23]`). -/
private theorem fo_finish {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_ok) (P : Prop) [Decidable P]
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * if P then 25 else 23)) :
    ∃ t, Steps image s 2 2 t ∧ (t.getReg .x10 = if P then 3#64 else 0#64) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  by_cases hP : P
  · rw [if_pos hP] at hpc
    have hst := symRun_reloc foOkS (by rfl) (show CodeAt image _ foOk by simpa [foOk] using CodeAt.sub hc 25 1 (by decide)) s hpc (by simp [Result.obligs, foOkS.res, Oblig.all])
    set u := foOkS.res.st.toState s (foOkS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 25)) - 0x1000#64)) with hu
    have hupc : u.pc = b + BitVec.ofNat 64 (4 * 26) := by simp only [hu, SymState.toState_pc, foOkS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
    have hur : RegsPreserved [.x10] s u := SymState.regsPreserved rfl s _
    refine ⟨_, Steps.of_eq (hst.trans (Steps.of_ret hc 26 rfl u hupc)) rfl rfl, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
    · rw [MachineState.getReg_setPC, if_pos hP]; simp [hu, foOkS.res, RegFile.get, E.eval]
    · change u.getReg .x1 &&& ~~~1#64 = _; rw [hur .x1 (by decide)]
    · rw [MachineState.getReg_setPC]; exact hur r hr
    · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
  · rw [if_neg hP] at hpc
    have hst := symRun_reloc foFailS (by rfl) (show CodeAt image _ foFail by simpa [foFail] using CodeAt.sub hc 23 1 (by decide)) s hpc (by simp [Result.obligs, foFailS.res, Oblig.all])
    set u := foFailS.res.st.toState s (foFailS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with hu
    have hupc : u.pc = b + BitVec.ofNat 64 (4 * 24) := by simp only [hu, SymState.toState_pc, foFailS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
    have hur : RegsPreserved [.x10] s u := SymState.regsPreserved rfl s _
    refine ⟨_, Steps.of_eq (hst.trans (Steps.of_ret hc 24 rfl u hupc)) rfl rfl, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
    · rw [MachineState.getReg_setPC, if_neg hP]; simp [hu, foFailS.res, RegFile.get, E.eval]
    · change u.getReg .x1 &&& ~~~1#64 = _; rw [hur .x1 (by decide)]
    · rw [MachineState.getReg_setPC]; exact hur r hr
    · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a

private theorem bv_geu_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ((!BitVec.ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) = true) ↔ y ≤ x := by
  simp only [BitVec.ult, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, Bool.not_eq_true', decide_eq_false_iff_not]; omega

private theorem bv_ltu_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = true) ↔ x < y := by
  simp only [BitVec.ult, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, decide_eq_true_eq]

/-- Clause 1 (`[8..12]`): `3 ≤ d0 ∨ m - 3 ≤ d2 ∨ m ≤ d1` -> `[13]` else `[23]`. -/
private theorem fo_c1 {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_ok) (m d0 d1 d2 : Nat)
    (hm : m = 9 ∨ m = 10) (hd0 : d0 < 2 ^ 64) (hd1 : d1 < 2 ^ 64) (hd2 : d2 < 2 ^ 64)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 8))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 m) (h7 : s.getReg .x7 = BitVec.ofNat 64 d0)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 d1) (h10 : s.getReg .x10 = BitVec.ofNat 64 d2) :
    ∃ u k, k ≤ 5 ∧ Steps image s k k u ∧ RegsPreserved [.x5] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.pc = b + BitVec.ofNat 64 (4 * if 3 ≤ d0 ∨ m - 3 ≤ d2 ∨ m ≤ d1 then 13 else 23) := by
  have hm3 : (BitVec.ofNat 64 m + 0xfffffffffffffffd#64 : Word) = BitVec.ofNat 64 (m - 3) := by rcases hm with rfl | rfl <;> decide
  have hst1 := symRun_reloc foC1aS (by rfl) (show CodeAt image _ foC1a by simpa [foC1a] using CodeAt.sub hc 8 2 (by decide)) s hpc (by simp [Result.obligs, foC1aS.res, Oblig.all])
  set u1 := foC1aS.res.st.toState s (foC1aS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 8)) - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x5] s u1 := SymState.regsPreserved rfl s _
  have hm1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases h1 : 3 ≤ d0
  · refine ⟨u1, 2, by omega, hst1, hr1, hm1, ?_⟩
    rw [if_pos (Or.inl h1)]
    simp only [hu1, SymState.toState_pc, foC1aS.res, E.eval, BinOp.eval, h7, CmpOp.eval]
    rw [if_pos ((bv_geu_iff hd0 (by omega)).2 h1)]; exact bv_reloc_off b _ _ _ rfl
  · have hp1 : u1.pc = b + BitVec.ofNat 64 (4 * 10) := by
      simp only [hu1, SymState.toState_pc, foC1aS.res, E.eval, BinOp.eval, h7, CmpOp.eval]
      rw [if_neg (by rw [bv_geu_iff hd0 (by omega)]; exact h1)]; exact bv_reloc_off b _ _ _ rfl
    have hst2 := symRun_reloc foC1bS (by rfl) (show CodeAt image _ foC1b by simpa [foC1b] using CodeAt.sub hc 10 2 (by decide)) u1 hp1 (by simp [Result.obligs, foC1bS.res, Oblig.all])
    set u2 := foC1bS.res.st.toState u1 (foC1bS.res.pc.eval u1 + ((b + BitVec.ofNat 64 (4 * 10)) - 0x1000#64)) with hu2
    have hr2 : RegsPreserved [.x5] u1 u2 := SymState.regsPreserved rfl u1 _
    have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
    by_cases h2 : m - 3 ≤ d2
    · refine ⟨u2, 4, by omega, hst1.trans hst2, hr1.trans hr2 (fun _ h => h) (fun _ h => h), fun a => (hm2 a).trans (hm1 a), ?_⟩
      rw [if_pos (Or.inr (Or.inl h2))]
      simp only [hu2, SymState.toState_pc, foC1bS.res, E.eval, BinOp.eval, hr1 .x10 (by decide), hr1 .x6 (by decide), h10, h6, hm3, CmpOp.eval]
      rw [if_pos ((bv_geu_iff hd2 (by omega)).2 h2)]; exact bv_reloc_off b _ _ _ rfl
    · have hp2 : u2.pc = b + BitVec.ofNat 64 (4 * 12) := by
        simp only [hu2, SymState.toState_pc, foC1bS.res, E.eval, BinOp.eval, hr1 .x10 (by decide), hr1 .x6 (by decide), h10, h6, hm3, CmpOp.eval]
        rw [if_neg (by rw [bv_geu_iff hd2 (by omega)]; exact h2)]; exact bv_reloc_off b _ _ _ rfl
      have hst3 := symRun_reloc foC1cS (by rfl) (show CodeAt image _ foC1c by simpa [foC1c] using CodeAt.sub hc 12 1 (by decide)) u2 hp2 (by simp [Result.obligs, foC1cS.res, Oblig.all])
      set u3 := foC1cS.res.st.toState u2 (foC1cS.res.pc.eval u2 + ((b + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hu3
      have hr3 : RegsPreserved [] u2 u3 := SymState.regsPreserved rfl u2 _
      refine ⟨u3, 5, le_rfl, (hst1.trans hst2).trans hst3, (hr1.trans hr2 (fun _ h => h) (fun _ h => h)).trans hr3 (fun _ h => h) (by decide),
        fun a => (SymState.memEq_of_nil rfl u2 _ a).trans ((hm2 a).trans (hm1 a)), ?_⟩
      simp only [hu3, SymState.toState_pc, foC1cS.res, E.eval, hr2 .x28 (by decide), hr1 .x28 (by decide), hr2 .x6 (by decide), hr1 .x6 (by decide), h28, h6, CmpOp.eval]
      by_cases h3 : m ≤ d1
      · rw [if_pos (Or.inr (Or.inr h3)), if_neg (by rw [bv_ltu_iff hd1 (by omega)]; omega)]; exact bv_reloc_off b _ _ _ rfl
      · rw [if_pos ((bv_ltu_iff hd1 (by omega)).2 (by omega)), if_neg (fun h => h.elim h1 (fun h => h.elim h2 h3))]; exact bv_reloc_off b _ _ _ rfl

/-- Clause 2 (`[13..17]`): `3 ≤ d1 ∨ 6 ≤ d0 ∨ m ≤ d2` -> `[18]` else `[23]`. -/
private theorem fo_c2 {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_ok) (m d0 d1 d2 : Nat)
    (hm : m = 9 ∨ m = 10) (hd0 : d0 < 2 ^ 64) (hd1 : d1 < 2 ^ 64) (hd2 : d2 < 2 ^ 64)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 13))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 m) (h7 : s.getReg .x7 = BitVec.ofNat 64 d0)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 d1) (h10 : s.getReg .x10 = BitVec.ofNat 64 d2) :
    ∃ u k, k ≤ 5 ∧ Steps image s k k u ∧ RegsPreserved [.x5] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.pc = b + BitVec.ofNat 64 (4 * if 3 ≤ d1 ∨ 6 ≤ d0 ∨ m ≤ d2 then 18 else 23) := by
  have hst1 := symRun_reloc foC2aS (by rfl) (show CodeAt image _ foC2a by simpa [foC2a] using CodeAt.sub hc 13 2 (by decide)) s hpc (by simp [Result.obligs, foC2aS.res, Oblig.all])
  set u1 := foC2aS.res.st.toState s (foC2aS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x5] s u1 := SymState.regsPreserved rfl s _
  have hm1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases h1 : 3 ≤ d1
  · refine ⟨u1, 2, by omega, hst1, hr1, hm1, ?_⟩
    rw [if_pos (Or.inl h1)]
    simp only [hu1, SymState.toState_pc, foC2aS.res, E.eval, BinOp.eval, h28, CmpOp.eval]
    rw [if_pos ((bv_geu_iff hd1 (by omega)).2 h1)]; exact bv_reloc_off b _ _ _ rfl
  · have hp1 : u1.pc = b + BitVec.ofNat 64 (4 * 15) := by
      simp only [hu1, SymState.toState_pc, foC2aS.res, E.eval, BinOp.eval, h28, CmpOp.eval]
      rw [if_neg (by rw [bv_geu_iff hd1 (by omega)]; exact h1)]; exact bv_reloc_off b _ _ _ rfl
    have hst2 := symRun_reloc foC2bS (by rfl) (show CodeAt image _ foC2b by simpa [foC2b] using CodeAt.sub hc 15 2 (by decide)) u1 hp1 (by simp [Result.obligs, foC2bS.res, Oblig.all])
    set u2 := foC2bS.res.st.toState u1 (foC2bS.res.pc.eval u1 + ((b + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with hu2
    have hr2 : RegsPreserved [.x5] u1 u2 := SymState.regsPreserved rfl u1 _
    have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
    by_cases h2 : 6 ≤ d0
    · refine ⟨u2, 4, by omega, hst1.trans hst2, hr1.trans hr2 (fun _ h => h) (fun _ h => h), fun a => (hm2 a).trans (hm1 a), ?_⟩
      rw [if_pos (Or.inr (Or.inl h2))]
      simp only [hu2, SymState.toState_pc, foC2bS.res, E.eval, BinOp.eval, hr1 .x7 (by decide), h7, CmpOp.eval]
      rw [if_pos ((bv_geu_iff hd0 (by omega)).2 h2)]; exact bv_reloc_off b _ _ _ rfl
    · have hp2 : u2.pc = b + BitVec.ofNat 64 (4 * 17) := by
        simp only [hu2, SymState.toState_pc, foC2bS.res, E.eval, BinOp.eval, hr1 .x7 (by decide), h7, CmpOp.eval]
        rw [if_neg (by rw [bv_geu_iff hd0 (by omega)]; exact h2)]; exact bv_reloc_off b _ _ _ rfl
      have hst3 := symRun_reloc foC2cS (by rfl) (show CodeAt image _ foC2c by simpa [foC2c] using CodeAt.sub hc 17 1 (by decide)) u2 hp2 (by simp [Result.obligs, foC2cS.res, Oblig.all])
      set u3 := foC2cS.res.st.toState u2 (foC2cS.res.pc.eval u2 + ((b + BitVec.ofNat 64 (4 * 17)) - 0x1000#64)) with hu3
      have hr3 : RegsPreserved [] u2 u3 := SymState.regsPreserved rfl u2 _
      refine ⟨u3, 5, le_rfl, (hst1.trans hst2).trans hst3, (hr1.trans hr2 (fun _ h => h) (fun _ h => h)).trans hr3 (fun _ h => h) (by decide),
        fun a => (SymState.memEq_of_nil rfl u2 _ a).trans ((hm2 a).trans (hm1 a)), ?_⟩
      simp only [hu3, SymState.toState_pc, foC2cS.res, E.eval, hr2 .x10 (by decide), hr1 .x10 (by decide), hr2 .x6 (by decide), hr1 .x6 (by decide), h10, h6, CmpOp.eval]
      by_cases h3 : m ≤ d2
      · rw [if_pos (Or.inr (Or.inr h3)), if_neg (by rw [bv_ltu_iff hd2 (by omega)]; omega)]; exact bv_reloc_off b _ _ _ rfl
      · rw [if_pos ((bv_ltu_iff hd2 (by omega)).2 (by omega)), if_neg (fun h => h.elim h1 (fun h => h.elim h2 h3))]; exact bv_reloc_off b _ _ _ rfl

/-- Clause 3 (`[18..22]`): `m - 6 ≤ d2 ∨ m - 3 ≤ d1 ∨ m ≤ d0` -> `[25]` else `[23]`. -/
private theorem fo_c3 {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_ok) (m d0 d1 d2 : Nat)
    (hm : m = 9 ∨ m = 10) (hd0 : d0 < 2 ^ 64) (hd1 : d1 < 2 ^ 64) (hd2 : d2 < 2 ^ 64)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 18))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 m) (h7 : s.getReg .x7 = BitVec.ofNat 64 d0)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 d1) (h10 : s.getReg .x10 = BitVec.ofNat 64 d2) :
    ∃ u k, k ≤ 5 ∧ Steps image s k k u ∧ RegsPreserved [.x5] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.pc = b + BitVec.ofNat 64 (4 * if m - 6 ≤ d2 ∨ m - 3 ≤ d1 ∨ m ≤ d0 then 25 else 23) := by
  have hm6 : (BitVec.ofNat 64 m + 0xfffffffffffffffa#64 : Word) = BitVec.ofNat 64 (m - 6) := by rcases hm with rfl | rfl <;> decide
  have hm3 : (BitVec.ofNat 64 m + 0xfffffffffffffffd#64 : Word) = BitVec.ofNat 64 (m - 3) := by rcases hm with rfl | rfl <;> decide
  have hst1 := symRun_reloc foC3aS (by rfl) (show CodeAt image _ foC3a by simpa [foC3a] using CodeAt.sub hc 18 2 (by decide)) s hpc (by simp [Result.obligs, foC3aS.res, Oblig.all])
  set u1 := foC3aS.res.st.toState s (foC3aS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 18)) - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x5] s u1 := SymState.regsPreserved rfl s _
  have hm1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases h1 : m - 6 ≤ d2
  · refine ⟨u1, 2, by omega, hst1, hr1, hm1, ?_⟩
    rw [if_pos (Or.inl h1)]
    simp only [hu1, SymState.toState_pc, foC3aS.res, E.eval, BinOp.eval, h10, h6, hm6, CmpOp.eval]
    rw [if_pos ((bv_geu_iff hd2 (by omega)).2 h1)]; exact bv_reloc_off b _ _ _ rfl
  · have hp1 : u1.pc = b + BitVec.ofNat 64 (4 * 20) := by
      simp only [hu1, SymState.toState_pc, foC3aS.res, E.eval, BinOp.eval, h10, h6, hm6, CmpOp.eval]
      rw [if_neg (by rw [bv_geu_iff hd2 (by omega)]; exact h1)]; exact bv_reloc_off b _ _ _ rfl
    have hst2 := symRun_reloc foC3bS (by rfl) (show CodeAt image _ foC3b by simpa [foC3b] using CodeAt.sub hc 20 2 (by decide)) u1 hp1 (by simp [Result.obligs, foC3bS.res, Oblig.all])
    set u2 := foC3bS.res.st.toState u1 (foC3bS.res.pc.eval u1 + ((b + BitVec.ofNat 64 (4 * 20)) - 0x1000#64)) with hu2
    have hr2 : RegsPreserved [.x5] u1 u2 := SymState.regsPreserved rfl u1 _
    have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
    by_cases h2 : m - 3 ≤ d1
    · refine ⟨u2, 4, by omega, hst1.trans hst2, hr1.trans hr2 (fun _ h => h) (fun _ h => h), fun a => (hm2 a).trans (hm1 a), ?_⟩
      rw [if_pos (Or.inr (Or.inl h2))]
      simp only [hu2, SymState.toState_pc, foC3bS.res, E.eval, BinOp.eval, hr1 .x28 (by decide), hr1 .x6 (by decide), h28, h6, hm3, CmpOp.eval]
      rw [if_pos ((bv_geu_iff hd1 (by omega)).2 h2)]; exact bv_reloc_off b _ _ _ rfl
    · have hp2 : u2.pc = b + BitVec.ofNat 64 (4 * 22) := by
        simp only [hu2, SymState.toState_pc, foC3bS.res, E.eval, BinOp.eval, hr1 .x28 (by decide), hr1 .x6 (by decide), h28, h6, hm3, CmpOp.eval]
        rw [if_neg (by rw [bv_geu_iff hd1 (by omega)]; exact h2)]; exact bv_reloc_off b _ _ _ rfl
      have hst3 := symRun_reloc foC3cS (by rfl) (show CodeAt image _ foC3c by simpa [foC3c] using CodeAt.sub hc 22 1 (by decide)) u2 hp2 (by simp [Result.obligs, foC3cS.res, Oblig.all])
      set u3 := foC3cS.res.st.toState u2 (foC3cS.res.pc.eval u2 + ((b + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hu3
      have hr3 : RegsPreserved [] u2 u3 := SymState.regsPreserved rfl u2 _
      refine ⟨u3, 5, le_rfl, (hst1.trans hst2).trans hst3, (hr1.trans hr2 (fun _ h => h) (fun _ h => h)).trans hr3 (fun _ h => h) (by decide),
        fun a => (SymState.memEq_of_nil rfl u2 _ a).trans ((hm2 a).trans (hm1 a)), ?_⟩
      simp only [hu3, SymState.toState_pc, foC3cS.res, E.eval, hr2 .x7 (by decide), hr1 .x7 (by decide), hr2 .x6 (by decide), hr1 .x6 (by decide), h7, h6, CmpOp.eval]
      by_cases h3 : m ≤ d0
      · rw [if_pos (Or.inr (Or.inr h3)), if_pos ((bv_geu_iff hd0 (by omega)).2 h3)]; exact bv_reloc_off b _ _ _ rfl
      · rw [if_neg (by rw [bv_geu_iff hd0 (by omega)]; exact h3), if_neg (fun h => h.elim h1 (fun h => h.elim h2 h3))]; exact bv_reloc_off b _ _ _ rfl

theorem foldOk_of {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_ok) : FoldOk image b := by
  intro s l ds hpc hl h10 hw hds
  have hN := foNat l hl
  have hst0 := symRun_reloc foHeadS (by rfl) (show CodeAt image b foHead by simpa [foHead] using CodeAt.sub hc 0 8 (by decide)) s hpc (by
    simp only [Result.obligs, foHeadS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h10]
    clear * - hl; interval_cases l <;> decide)
  set u := foHeadS.res.st.toState s (foHeadS.res.pc.eval s + (b - 0x1000#64)) with hu
  have hupc : u.pc = b + BitVec.ofNat 64 (4 * 8) := by
    simp only [hu, SymState.toState_pc, foHeadS.res, E.eval]; exact bv_reloc_eq b _ _ rfl
  have hur : RegsPreserved [.x5, .x6, .x7, .x10, .x28] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u6 : u.getReg .x6 = BitVec.ofNat 64 (foldM l) := by
    simp only [hu, SymState.toState_getReg, foHeadS.res, RegFile.get, E.eval, BinOp.eval, h10]
    rcases hN with ⟨hL, _, hM, -⟩ | ⟨hL, _, hM, -⟩ <;> (rw [hL, hM]; decide)
  have u7 : u.getReg .x7 = BitVec.ofNat 64 (ds.getD (foldA l) 0) := by
    simp only [hu, SymState.toState_getReg, foHeadS.res, RegFile.get, E.eval, BinOp.eval, h10]
    exact (congrArg s.getMem (by rcases hN with ⟨hL, hA, -⟩ | ⟨hL, hA, -⟩ <;> (rw [hL, hA]; decide))).trans (hw (foldA l) (by omega))
  have u28 : u.getReg .x28 = BitVec.ofNat 64 (ds.getD (foldA l + 1) 0) := by
    simp only [hu, SymState.toState_getReg, foHeadS.res, RegFile.get, E.eval, BinOp.eval, h10]
    exact (congrArg s.getMem (by rcases hN with ⟨hL, hA, -⟩ | ⟨hL, hA, -⟩ <;> (rw [hL, hA]; decide))).trans (hw (foldA l + 1) (by omega))
  have u10 : u.getReg .x10 = BitVec.ofNat 64 (ds.getD (foldA l + 2) 0) := by
    simp only [hu, SymState.toState_getReg, foHeadS.res, RegFile.get, E.eval, BinOp.eval, h10]
    exact (congrArg s.getMem (by rcases hN with ⟨hL, hA, -⟩ | ⟨hL, hA, -⟩ <;> (rw [hL, hA]; decide))).trans (hw (foldA l + 2) (by omega))
  have hm : foldM l = 9 ∨ foldM l = 10 := by omega
  have hd0 := hds (foldA l) (by omega)
  have hd1 := hds (foldA l + 1) (by omega)
  have hd2 := hds (foldA l + 2) (by omega)
  obtain ⟨v1, k1, hk1, st1, rv1, mv1, pv1⟩ := fo_c1 hc (foldM l) _ _ _ hm hd0 hd1 hd2 u hupc u6 u7 u28 u10
  by_cases hC1 : 3 ≤ ds.getD (foldA l) 0 ∨ foldM l - 3 ≤ ds.getD (foldA l + 2) 0 ∨ foldM l ≤ ds.getD (foldA l + 1) 0
  · rw [if_pos hC1] at pv1
    obtain ⟨v2, k2, hk2, st2, rv2, mv2, pv2⟩ := fo_c2 hc (foldM l) _ _ _ hm hd0 hd1 hd2 v1 pv1
      (by rw [rv1 .x6 (by decide), u6]) (by rw [rv1 .x7 (by decide), u7]) (by rw [rv1 .x28 (by decide), u28]) (by rw [rv1 .x10 (by decide), u10])
    by_cases hC2 : 3 ≤ ds.getD (foldA l + 1) 0 ∨ 6 ≤ ds.getD (foldA l) 0 ∨ foldM l ≤ ds.getD (foldA l + 2) 0
    · rw [if_pos hC2] at pv2
      obtain ⟨v3, k3, hk3, st3, rv3, mv3, pv3⟩ := fo_c3 hc (foldM l) _ _ _ hm hd0 hd1 hd2 v2 pv2
        (by rw [rv2 .x6 (by decide), rv1 .x6 (by decide), u6]) (by rw [rv2 .x7 (by decide), rv1 .x7 (by decide), u7])
        (by rw [rv2 .x28 (by decide), rv1 .x28 (by decide), u28]) (by rw [rv2 .x10 (by decide), rv1 .x10 (by decide), u10])
      obtain ⟨t, st4, t10, tpc, rt, mt⟩ := fo_finish hc (foldM l - 6 ≤ ds.getD (foldA l + 2) 0 ∨ foldM l - 3 ≤ ds.getD (foldA l + 1) 0 ∨ foldM l ≤ ds.getD (foldA l) 0) v3 pv3
      have hall : RegsPreserved [.x5, .x6, .x7, .x10, .x28] s t :=
        (((hur.trans rv1 (fun _ h => h) (by decide)).trans rv2 (fun _ h => h) (by decide)).trans rv3 (fun _ h => h) (by decide)).trans rt (fun _ h => h) (by decide)
      refine ⟨t, 8 + k1 + k2 + k3 + 2, by omega, (((hst0.trans st1).trans st2).trans st3).trans st4, ?_, ?_, hall, fun a => by rw [mt, mv3, mv2, mv1, hum]⟩
      · rw [t10]; apply if_congr _ rfl rfl; unfold FoldOK; dsimp only; exact ⟨fun h3 => ⟨hC1, hC2, h3⟩, fun h => h.2.2⟩
      · rw [tpc, rv3 .x1 (by decide), rv2 .x1 (by decide), rv1 .x1 (by decide), hur .x1 (by decide)]
    · rw [if_neg hC2] at pv2
      obtain ⟨t, st3, t10, tpc, rt, mt⟩ := fo_finish hc False v2 (by simpa using pv2)
      have hall : RegsPreserved [.x5, .x6, .x7, .x10, .x28] s t :=
        ((hur.trans rv1 (fun _ h => h) (by decide)).trans rv2 (fun _ h => h) (by decide)).trans rt (fun _ h => h) (by decide)
      refine ⟨t, 8 + k1 + k2 + 2, by omega, ((hst0.trans st1).trans st2).trans st3, ?_, ?_, hall, fun a => by rw [mt, mv2, mv1, hum]⟩
      · rw [t10, if_neg id, if_neg (by unfold FoldOK; dsimp only; intro h; exact hC2 h.2.1)]
      · rw [tpc, rv2 .x1 (by decide), rv1 .x1 (by decide), hur .x1 (by decide)]
  · rw [if_neg hC1] at pv1
    obtain ⟨t, st2, t10, tpc, rt, mt⟩ := fo_finish hc False v1 (by simpa using pv1)
    have hall : RegsPreserved [.x5, .x6, .x7, .x10, .x28] s t :=
      (hur.trans rv1 (fun _ h => h) (by decide)).trans rt (fun _ h => h) (by decide)
    refine ⟨t, 8 + k1 + 2, by omega, (hst0.trans st1).trans st2, ?_, ?_, hall, fun a => by rw [mt, mv1, hum]⟩
    · rw [t10, if_neg id, if_neg (by unfold FoldOK; dsimp only; intro h; exact hC1 h.1)]
    · rw [tpc, rv1 .x1 (by decide), hur .x1 (by decide)]

theorem foldOk_SG : FoldOk Sign.image Sign.PC_CODE_fold_ok := foldOk_of Sections.sign_CODE_fold_ok_at

end Alias29.Images.FieldTree.Sr

