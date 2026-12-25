import Alias29JointDivRun
/- Adapted from 2756 Match search routines and S2795 word helpers. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Pre (htCarryT)
open Pk (allClob)
open Startup ShrincsGolfCandidate.S2795.Wire
open Alias29.Images.FieldTree.Sr
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree Alias29.Images.Dp
open Alias29.Images.FieldTree
open ShrincsGolfCandidate.S2795.Scheme
theorem ucnt_tail (u : MachineState) (hu : u.pc = uwP 17) (c n : Nat) (hn : n + 1 < 100)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * c)) (h6 : u.getReg .x6 = BitVec.ofNat 64 (n + 1)) : ∃ t, Steps Sign.image u 3 3 t ∧
      t.pc = (if n = 0 then uwP 20 else uwP 14) ∧ t.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * (c + 1)) ∧ t.getReg .x6 = BitVec.ofNat 64 n ∧
      RegsPreserved [.x5, .x6] u t ∧ ∀ a, t.getMem a = u.getMem a := by
  refine ⟨_, uw_steps 17 3 wG (by decide) u hu (by simp [Result.obligs, wG.res, Oblig.all]), ?_, ?_, ?_, SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _⟩
  · simp only [Result.toState_pc, wG.res, E.eval, BinOp.eval, CmpOp.eval, h6, ofN_dec, bne_iff_ne]
    by_cases h0 : n = 0
    · rw [if_pos h0, if_neg (by rw [h0]; exact fun h => h rfl)]; decide
    · rw [if_neg h0, if_pos (ofN_ne (by omega) (by decide) h0)]; decide
  · change u.getReg .x5 + 8#64 = _
    rw [h5]; exact (BitVec.ofNat_add ..).symm
  · change u.getReg .x6 + 18446744073709551615#64 = _
    rw [h6, ofN_dec]

/-- The comparison. -/
theorem ucnt_cmp (s : MachineState) (hpc : s.pc = uwP 14) (c d w1 : Nat) (hc : c < 22) (hd : d < 2 ^ 64) (hw : w1 < 2 ^ 64)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * c)) (h7 : s.getReg .x7 = BitVec.ofNat 64 w1) (hm : s.getMem (BitVec.ofNat 64 (0x1260 + 8 * c)) = BitVec.ofNat 64 d) :
    ∃ t, Steps Sign.image s 2 2 t ∧ t.pc = (if d = w1 then uwP 16 else uwP 17) ∧ RegsPreserved [.x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e5 : s.getReg .x5 + 608#64 = BitVec.ofNat 64 (0x1260 + 8 * c) := by
    rw [h5, ← BitVec.ofNat_add, show 0x1000 + 8 * c + 608 = 0x1260 + 8 * c by omega]
  have hv : accessValid (s.getReg .x5 + 608#64) 8 = true := by
    rw [e5]; exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  refine ⟨_, uw_steps 14 2 wE (by decide) s hpc (by simpa [Result.obligs, wE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, wE.res, E.eval, BinOp.eval, CmpOp.eval, e5, h7, hm, bne_iff_ne]
  by_cases h : d = w1
  · rw [if_pos h, if_neg (by rw [h]; exact fun h => h rfl)]; decide
  · rw [if_neg h, if_pos (ofN_ne hd hw h)]; decide

theorem ucnt_inc (s : MachineState) (hpc : s.pc = uwP 16) : ∃ t, Steps Sign.image s 1 1 t ∧ t.pc = uwP 17 ∧ t.getReg .x28 = s.getReg .x28 + 1#64 ∧
    RegsPreserved [.x28] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, uw_steps 16 1 wF (by decide) s hpc (by simp [Result.obligs, wF.res, Oblig.all]), by simp only [Result.toState_pc, wF.res, E.eval]; decide, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-- One round of the count. -/
theorem ucnt_step (s : MachineState) (hpc : s.pc = uwP 14) (c d w1 n k : Nat) (hc : c < 22) (hd : d < 2 ^ 64) (hw : w1 < 2 ^ 64) (hn : n + 1 < 100)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * c)) (h6 : s.getReg .x6 = BitVec.ofNat 64 (n + 1)) (h7 : s.getReg .x7 = BitVec.ofNat 64 w1)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 k) (hm : s.getMem (BitVec.ofNat 64 (0x1260 + 8 * c)) = BitVec.ofNat 64 d) :
    ∃ t j, j ≤ 6 ∧ Steps Sign.image s j j t ∧ t.pc = (if n = 0 then uwP 20 else uwP 14) ∧ t.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * (c + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 n ∧ t.getReg .x28 = BitVec.ofNat 64 (k + if d = w1 then 1 else 0) ∧
      RegsPreserved [.x5, .x6, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t1, s1, p1, r1, m1⟩ := ucnt_cmp s hpc c d w1 hc hd hw h5 h7 hm
  by_cases h : d = w1
  · rw [if_pos h] at p1
    obtain ⟨t2, s2, p2, v2, r2, m2⟩ := ucnt_inc t1 p1
    obtain ⟨t, s3, p3, v5, v6, r3, m3⟩ := ucnt_tail t2 p2 c n hn (by rw [r2 _ (by decide), r1 _ (by decide), h5]) (by rw [r2 _ (by decide), r1 _ (by decide), h6])
    refine ⟨t, 6, le_rfl, (s1.trans s2).trans s3, p3, v5, v6, ?_, ?_, fun a => by rw [m3, m2, m1]⟩
    · rw [r3 _ (by decide), v2, r1 _ (by decide), h28, if_pos h]; exact (BitVec.ofNat_add ..).symm
    · exact (r1.trans r2 (c := [.x5, .x6, .x28, .x29]) (by decide) (by decide)).trans r3 (by decide) (by decide)
  · rw [if_neg h] at p1
    obtain ⟨t, s3, p3, v5, v6, r3, m3⟩ := ucnt_tail t1 p1 c n hn (by rw [r1 _ (by decide), h5]) (by rw [r1 _ (by decide), h6])
    exact ⟨t, 5, by decide, s1.trans s3, p3, v5, v6, by rw [r3 _ (by decide), r1 _ (by decide), h28, if_neg h, Nat.add_zero],
      r1.trans r3 (by decide) (by decide), fun a => by rw [m3, m1]⟩

theorem ucnt_loop (w1 : Nat) (hw : w1 < 2 ^ 64) (v : List Nat) (hv : v.length ≤ 22) (hd : ∀ d ∈ v, d < 2 ^ 64) : ∀ (n c k : Nat) (s : MachineState), c + (n + 1) = v.length → k ≤ c →
    s.pc = uwP 14 → (∀ c < v.length, s.getMem (BitVec.ofNat 64 (0x1260 + 8 * c)) = BitVec.ofNat 64 (v.getD c 0)) →
    s.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * c) → s.getReg .x6 = BitVec.ofNat 64 (n + 1) → s.getReg .x7 = BitVec.ofNat 64 w1 →
    s.getReg .x28 = BitVec.ofNat 64 k →
    ∃ t j, j ≤ 6 * (n + 1) ∧ Steps Sign.image s j j t ∧ t.pc = uwP 20 ∧ t.getReg .x28 = BitVec.ofNat 64 (k + (v.drop c).count w1) ∧
      RegsPreserved [.x5, .x6, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro n
  induction n with
  | zero =>
    intro c k s hc hk hpc hm h5 h6 h7 h28
    have hcl : c < v.length := by omega
    obtain ⟨t, j, hj, st, p, v5, v6, v28, r, m⟩ := ucnt_step s hpc c _ w1 0 k (by omega) (by rw [← List.getElem_eq_getD (h := hcl)]; exact hd _ (List.getElem_mem _)) hw (by omega) h5 h6 h7 h28 (hm c hcl)
    refine ⟨t, j, hj, st, p, ?_, r, m⟩
    rw [v28, List.drop_eq_getElem_cons hcl, List.drop_eq_nil_of_le (by omega), ← List.getElem_eq_getD (h := hcl)]
    simp [List.count_cons]
  | succ n ih =>
    intro c k s hc hk hpc hm h5 h6 h7 h28
    have hcl : c < v.length := by omega
    obtain ⟨t, j, hj, st, p, v5, v6, v28, r, m⟩ := ucnt_step s hpc c _ w1 (n + 1) k (by omega) (by rw [← List.getElem_eq_getD (h := hcl)]; exact hd _ (List.getElem_mem _)) hw (by omega) h5 h6 h7 h28 (hm c hcl)
    obtain ⟨t', j', hj', st', p', w28, r', m'⟩ := ih (c + 1) _ t (by omega) (by split <;> omega) p (fun c h => (m _).trans (hm c h)) v5 v6 ((r _ (by decide)).trans h7) v28
    refine ⟨t', j + j', by omega, st.trans st', p', ?_, r.trans r' (fun _ h => h) (fun _ h => h), fun a => (m' a).trans (m a)⟩
    rw [w28, List.drop_eq_getElem_cons hcl, List.count_cons, ← List.getElem_eq_getD (h := hcl)]
    simp only [beq_iff_eq]; congr 1; omega

/-- What `unrank_wots` does in the sign program (`unrankWots_spec` at `wotsAt_SG`). -/
def UnrankSG : Prop := ∀ (s : MachineState), s.pc = Sign.PC_CODE_divmod_128_64 + WOTS_unrank_wots → ∀ (l rk : Nat) (m : Word),
    l < 4 → rk < N_HTX l → MetaAt s m l → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES → DpInMem s (dpA l) (htW l) (htV l) → StackOK s 48 →
    s.getReg .x10 = m → s.getReg .x11 = BitVec.ofNat 64 rk → s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) →
    ∃ t k cyc, k ≤ 13000 ∧ cyc ≤ 13500 ∧ Steps Sign.image s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧ WDigs t (unrankWots l rk) (htL l)

/-- Metadata address and stack pointer of the word part. -/
structure WI (U : Up) (F : Nat) (s : MachineState) : Prop where
  sp : s.getReg .x2 = BitVec.ofNat 64 F
  s11 : s.getReg .x27 = BitVec.ofNat 64 UB
  fix : UFix U s

theorem ubA (k : Nat) : BitVec.ofNat 64 UB + BitVec.ofNat 64 k = BitVec.ofNat 64 (UB + k) := (BitVec.ofNat_add ..).symm

theorem wA_run (s : MachineState) (hpc : s.pc = uwP 0) (F : Nat) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h8 : F % 8 = 0) (hF : F + 144 ≤ 2 ^ 24) :
    ∃ t, Steps Sign.image s 1 1 t ∧ t.pc = uwP 1 ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = if a = BitVec.ofNat 64 (F + 136) then s.getReg .x1 else s.getMem a := by
  have e : BitVec.ofNat 64 F + 136#64 = BitVec.ofNat 64 (F + 136) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uw_steps 0 1 wA (by decide) s hpc ?_, by simp only [Result.toState_pc, wA.res, E.eval]; decide, fun r => SymState.regsPreserved (clob := []) rfl s _ r (List.not_mem_nil), fun a => ?_⟩
  · simp only [Result.obligs, wA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h2, e, av (n := F + 136) (by omega) (by omega), and_true]
  · rw [← e, ← h2]; rfl

theorem wB_run (s : MachineState) (hpc : s.pc = uwP 1) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) : ∃ t, Steps Sign.image s 4 4 t ∧ t.pc = Sign.PC_CODE_divmod_128_64 + WOTS_unrank_wots ∧
    t.getReg .x1 = uwP 5 ∧ t.getReg .x10 = ub s 104 ∧ t.getReg .x11 = s.getReg .x28 ∧ t.getReg .x12 = s.getReg .x29 ∧ RegsPreserved [.x1, .x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, uw_steps 1 4 wB (by decide) s hpc ?_, by simp only [Result.toState_pc, wB.res, E.eval]; decide, by simp only [Result.toState_getReg, wB.res, RegFile.get, E.eval]; decide, ?_, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, wB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h27]; decide
  · simp only [Result.toState_getReg, wB.res, RegFile.get, E.eval, BinOp.eval, h27, ubA]
  all_goals simp only [Result.toState_getReg, wB.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]

theorem wC_run (s : MachineState) (hpc : s.pc = uwP 5) (m : Nat) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (hm : ub s 104 = BitVec.ofNat 64 m) (hm8 : m % 8 = 0) (hmm : m + 128 ≤ 2 ^ 24) :
    ∃ t, Steps Sign.image s 3 3 t ∧ t.pc = Sign.PC_CODE_fold_ok ∧ t.getReg .x1 = uwP 8 ∧ t.getReg .x10 = s.getMem (BitVec.ofNat 64 (m + 24)) ∧
      RegsPreserved [.x1, .x6, .x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hm' : s.getMem (BitVec.ofNat 64 UB + 104#64) = BitVec.ofNat 64 m := by rw [ubA]; exact hm
  have e : BitVec.ofNat 64 m + 24#64 = BitVec.ofNat 64 (m + 24) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uw_steps 5 3 wC (by decide) s hpc ?_, by simp only [Result.toState_pc, wC.res, E.eval] <;> decide, by simp only [Result.toState_getReg, wC.res, RegFile.get, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, wC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h27, hm', e, av (n := m + 24) (by omega) (by omega), true_and, and_true]; decide
  · simp only [Result.toState_getReg, wC.res, RegFile.get, E.eval, BinOp.eval, h27, hm', e]

theorem wD_run (s : MachineState) (hpc : s.pc = uwP 8) (m : Nat) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (hm : ub s 104 = BitVec.ofNat 64 m) (hm8 : m % 8 = 0) (hmm : m + 128 ≤ 2 ^ 24) :
    ∃ t, Steps Sign.image s 6 6 t ∧ t.pc = uwP 14 ∧ t.getReg .x5 = 0x1000#64 ∧ t.getReg .x6 = s.getMem (BitVec.ofNat 64 (m + 24)) ∧
      t.getReg .x7 = s.getMem (BitVec.ofNat 64 (m + 32)) + 18446744073709551615#64 ∧ t.getReg .x28 = 0#64 ∧ RegsPreserved [.x5, .x6, .x7, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hm' : s.getMem (BitVec.ofNat 64 UB + 104#64) = BitVec.ofNat 64 m := by rw [ubA]; exact hm
  have e : BitVec.ofNat 64 m + 24#64 = BitVec.ofNat 64 (m + 24) := (BitVec.ofNat_add ..).symm
  have e' : BitVec.ofNat 64 m + 32#64 = BitVec.ofNat 64 (m + 32) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uw_steps 8 6 wD (by decide) s hpc ?_, by simp only [Result.toState_pc, wD.res, E.eval]; decide, rfl, ?_, ?_, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, wD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h27, hm', e, e', av (n := m + 24) (by omega) (by omega), av (n := m + 32) (by omega) (by omega), true_and, and_true]; decide
  all_goals simp only [Result.toState_getReg, wD.res, RegFile.get, E.eval, BinOp.eval, h27, hm', e, e']

theorem wH_run (s : MachineState) (hpc : s.pc = uwP 20) (k : Nat) (hk : k < 2 ^ 64) (P : Prop) [Decidable P] (h28 : s.getReg .x28 = BitVec.ofNat 64 k)
    (h10 : s.getReg .x10 = if P then 3#64 else 0#64) :
    ∃ t, Steps Sign.image s 1 1 t ∧ t.pc = (if k < 3 ∧ P then Sign.PC_CODE_u_hit else uwP 21) ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, uw_steps 20 1 wH (by decide) s hpc (by simp [Result.obligs, wH.res, Oblig.all]), ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, wH.res, E.eval, CmpOp.eval, h28, h10, BitVec.ult, bv_ofNat_toNat_of_lt hk, decide_eq_true_eq]
  by_cases hP : P
  · by_cases h : k < 3
    · rw [if_pos hP, if_pos (show k < (3#64 : Word).toNat from h), if_pos ⟨h, hP⟩] <;> decide
    · rw [if_pos hP, if_neg (show ¬ k < (3#64 : Word).toNat from h), if_neg (fun q => h q.1)]; decide
  · rw [if_neg hP, if_neg (show ¬ k < (0#64 : Word).toNat from Nat.not_lt_zero k), if_neg (fun q => hP q.2)]; decide

theorem wI_run (s : MachineState) (hpc : s.pc = uwP 21) (j : Nat) (hj : j < 2 ^ 64) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (h : ub s 120 = BitVec.ofNat 64 j) :
    ∃ t, Steps Sign.image s 2 2 t ∧ t.pc = (if j = 0 then ufP else uwP 23) ∧ t.getReg .x5 = BitVec.ofNat 64 j ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h' : s.getMem (BitVec.ofNat 64 UB + 120#64) = BitVec.ofNat 64 j := by rw [ubA]; exact h
  refine ⟨_, uw_steps 21 2 wI (by decide) s hpc ?_, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, wI.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h27]; decide
  · simp only [Result.toState_pc, wI.res, E.eval, BinOp.eval, CmpOp.eval, h27, h', beq_iff_eq]
    by_cases c : j = 0
    · rw [if_pos c, if_pos (by rw [c])]; decide
    · rw [if_neg c, if_neg (ofN_ne hj (by decide) c)]; decide
  · simp only [Result.toState_getReg, wI.res, RegFile.get, E.eval, BinOp.eval, h27, h']

theorem wJ_run (s : MachineState) (hpc : s.pc = uwP 23) (j : Nat) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (h5 : s.getReg .x5 = BitVec.ofNat 64 (j + 1)) :
    ∃ t, Steps Sign.image s 2 2 t ∧ t.pc = uwP 25 ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = if a = BitVec.ofNat 64 (UB + 120) then BitVec.ofNat 64 j else s.getMem a := by
  refine ⟨_, uw_steps 23 2 wJ (by decide) s hpc ?_, by simp only [Result.toState_pc, wJ.res, E.eval]; decide, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [Result.obligs, wJ.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h27]; decide
  · rw [← ofN_dec (n := j), ← h5, ← ubA, ← h27]; rfl

theorem wK_run (s : MachineState) (hpc : s.pc = uwP 25) (F : Nat) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h8 : F % 8 = 0) (hF : F + 144 ≤ 2 ^ 24) :
    ∃ t, Steps Sign.image s 2 2 t ∧ t.pc = Sign.PC_CODE_sg_mt_pad ∧ t.getReg .x1 = s.getMem (BitVec.ofNat 64 (F + 136)) ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : BitVec.ofNat 64 F + 136#64 = BitVec.ofNat 64 (F + 136) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uw_steps 25 2 wK (by decide) s hpc ?_, by simp only [Result.toState_pc, wK.res, E.eval] <;> decide, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, wK.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h2, e, av (n := F + 136) (by omega) (by omega), and_true]
  · simp only [Result.toState_getReg, wK.res, RegFile.get, E.eval, BinOp.eval, h2, e]

/-- Registers of `u_const`. -/
def ucClob : List Reg := [.x5, .x6, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23]

/-- `u_const`. -/
theorem const_run (s : MachineState) (hpc : s.pc = Sign.PC_CODE_sg_mt_pad) (U : Up) (pt : Nat) (hU : UpOK U) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (fx : UFix U s) (hp : ub s 136 = BitVec.ofNat 64 pt) :
    ∃ t, Steps Sign.image s 13 13 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ OC U pt t ∧ RegsPreserved ucClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR := roLo; have hmm := hU.m; have hy := hU.y
  have mv := metaU hy.2 fx.mt
  have a1 : s.getMem (BitVec.ofNat 64 UB + 104#64) = BitVec.ofNat 64 U.m := by rw [ubA]; exact fx.m
  have a2 : s.getMem (BitVec.ofNat 64 UB + 136#64) = BitVec.ofNat 64 pt := by rw [ubA]; exact hp
  have a3 : s.getMem (BitVec.ofNat 64 UB + 96#64) = BitVec.ofNat 64 U.cr := by rw [ubA]; exact fx.cr
  have eA : ∀ k, BitVec.ofNat 64 U.m + BitVec.ofNat 64 k = BitVec.ofNat 64 (U.m + k) := fun k => (BitVec.ofNat_add ..).symm
  have b : ∀ k, k % 8 = 0 → k ≤ 120 → accessValid (BitVec.ofNat 64 (U.m + k)) 8 = true := fun k h h' => av (by omega) (by omega)
  have sK := symRun_sound kA (CodeAt.sub Sections.sign_CODE_sg_mt_pad_at 0 12 (by decide)) s (hpc.trans (by decide)) (by
    simp only [Result.obligs, kA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h27, a1, eA, b 72 (by decide) (by decide), b 80 (by decide) (by decide), b 88 (by decide) (by decide),
      b 64 (by decide) (by decide), b 48 (by decide) (by decide), true_and, and_true]
    decide)
  have pK : (kA.res.toState s).pc = Sign.PC_CODE_sg_mt_pad + BitVec.ofNat 64 (4 * 12) := by simp only [Result.toState_pc, kA.res, E.eval]; decide
  have rK : RegsPreserved ucClob s (kA.res.toState s) := SymState.regsPreserved rfl s _
  refine ⟨_, Steps.trans (k₁ := 12) (c₁ := 12) sK (Steps.of_ret Sections.sign_CODE_sg_mt_pad_at 12 rfl _ pK), ?_, ?_, fun r hr => by rw [MachineState.getReg_setPC]; exact rK r hr,
    fun a => by rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a⟩
  · rw [← rK .x1 (by decide)]; rfl
  · constructor <;> simp only [MachineState.getReg_setPC, Result.toState_getReg, kA.res, RegFile.get, E.eval, BinOp.eval, h27, a1, a2, a3, eA, mv.T, mv.lim, mv.N0, mv.N1, mv.ba, BitVec.add_zero]; rfl

theorem skip_eq {l W : Nat} (hW : htW l = W + 1) (ds : List Nat) : skipOK l ds = decide (ds.count W < 3 ∧ Fold.FoldOK l ds) := by
  unfold skipOK startsOf START_MAX; rw [hW, Nat.add_sub_cancel]; exact decide_eq_decide.mpr (and_congr_left' Nat.lt_succ_iff.symm)

theorem uc_sub (r : Reg) : r ∉ callerClob → r ≠ .x9 → r ≠ .x23 → r ∉ ucClob := by cases r <;> decide


end Alias29.Images.FieldTree.Sr.UO

