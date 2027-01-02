import Alias29SrContext
import Alias29AttemptLink
/- Adapted from 2756 Match/Machine/SignPre0. -/
namespace Alias29.Images.FieldTree.Pre
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Dp (Ret MemEqOutside)
open Startup (callerClob rv64_divu_ofNat)
open Alias29.Images.Tree (htN htHeight)
open Sr (mTop SKIP_K)
set_option maxRecDepth 5200
set_option linter.unusedSimpArgs false
abbrev RODATA_LO : Nat := 16775792
theorem accN0 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ 2 ^ 24) : accessValid (BitVec.ofNat 64 a) 8 = true := accessValid_of_align8 h8 hhi
abbrev ADDR_UB : Nat := 0x4900
def ubA (i : Nat) : Word := BitVec.ofNat 64 (ADDR_UB+i)
abbrev ADDR_AUTH0 : Word := 0x1360#64
def htCarryT (l : Nat) := if l%2 = 0 then 54398 else 55563
def CODE_hs_pre0 := unpack 32 55 Sections.CODE_hs_pre0
theorem codeAt_SG_hs_pre0 : CodeAt Sign.image Sign.PC_CODE_hs_pre0 CODE_hs_pre0 := Sections.sign_CODE_hs_pre0_at
def CODE_hs_coefs := (unpack 32 21 Sections.CODE_sg_mt_pad).drop 13
abbrev SG_PC_hs_coefs : Word := 0x2038#64
theorem codeAt_SG_hs_coefs : CodeAt Sign.image SG_PC_hs_coefs CODE_hs_coefs := by
  have e := CodeAt.sub Sections.sign_CODE_sg_mt_pad_at 13 8 (by decide)
  exact e
structure MetaV (s : MachineState) (m : Word) (l : Nat) : Prop where
  h : s.getMem m = BitVec.ofNat 64 (htHeight l)
  n : s.getMem (m + 8#64) = BitVec.ofNat 64 (htN l)
  L : s.getMem (m + 24#64) = BitVec.ofNat 64 (htL l)
  w : s.getMem (m + 32#64) = BitVec.ofNat 64 (htW l)
  T : s.getMem (m + 48#64) = BitVec.ofNat 64 (htCarryT l)
  cap : s.getMem (m + 56#64) = BitVec.ofNat 64 (if l = 0 then mTop 4 else mTop (l - 1))
set_option linter.unusedSimpArgs false

abbrev pP (i : Nat) : Word := Sign.PC_CODE_hs_pre0 + BitVec.ofNat 64 (4 * i)
abbrev pC (i n : Nat) : List (BitVec 32) := (CODE_hs_pre0.drop i).take n

abbrev q0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r2 := (.bin .add (.reg .x2) (.c 0xffffffffffffffd0#64)) }, [], []⟩, (.c 0x41f8#64), .endOfCode, 1, 1⟩
theorem q0 : (symRun {} (pC 0 1) (pP 0) 60) = some q0.res := by rfl
abbrev q1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [(⟨(some (.reg .x2)), 32#64⟩, (.reg .x27)), (⟨(some (.reg .x2)), 24#64⟩, (.reg .x22)), (⟨(some (.reg .x2)), 16#64⟩, (.reg .x21)), (⟨(some (.reg .x2)), 8#64⟩, (.reg .x20)), (⟨(some (.reg .x2)), 0#64⟩, (.reg .x1))], [.valid ⟨(some (.reg .x2)), 32#64⟩ 8, .valid ⟨(some (.reg .x2)), 24#64⟩ 8, .valid ⟨(some (.reg .x2)), 16#64⟩ 8, .valid ⟨(some (.reg .x2)), 8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0#64⟩ 8]⟩, (.c 0x420c#64), .endOfCode, 5, 5⟩
theorem q1 : (symRun {} (pC 1 5) (pP 1) 60) = some q1.res := by rfl
abbrev q2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.c 0xfffa70#64))
  ⟨⟨{ RegFile.init with r1 := (.c 0x4238#64), r5 := (.c 0x1000#64), r7 := e0, r14 := (.c 0x6400#64), r20 := (.c 0#64), r21 := (.bin .srl (.ld (.c 0x10e0#64)) e0), r22 := (.ld (.c 0x10e8#64)), r27 := (.c 0xfffa70#64) }, [], []⟩, (.c 0x2038#64), .jump, 11, 11⟩
theorem q2 : (symRun {} (pC 6 11) (pP 6) 60) = some q2.res := by rfl
abbrev q3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x4260#64), r10 := (.c 0#64), r11 := (.reg .x21), r12 := (.bin .xor (.reg .x22) (.c 1#64)), r13 := (.c 0#64), r14 := (.ld (.bin .add (.reg .x27) (.c 24#64))), r15 := (.bin .add (.ld (.bin .add (.reg .x27) (.c 32#64))) (.c 0xffffffffffffffff#64)), r16 := (.c 0x6400#64) }, [], [.valid ⟨(some (.reg .x27)), 32#64⟩ 8, .valid ⟨(some (.reg .x27)), 24#64⟩ 8]⟩, (.c 0x22d0#64), .jump, 10, 10⟩
theorem q3 : (symRun {} (pC 17 10) (pP 17) 60) = some q3.res := by rfl
abbrev q4.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 0x1000#64) }, [(⟨none, 0x1370#64⟩, (.reg .x12)), (⟨none, 0x1368#64⟩, (.reg .x11)), (⟨none, 0x1360#64⟩, (.reg .x10))], []⟩, (.c 0x4270#64), .endOfCode, 4, 4⟩
theorem q4 : (symRun {} (pC 27 4) (pP 27) 60) = some q4.res := by rfl
abbrev q5.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x4278#64), r12 := (.ld (.bin .add (.reg .x27) (.c 48#64))) }, [], [.valid ⟨(some (.reg .x27)), 48#64⟩ 8]⟩, (.c 0x2644#64), .jump, 2, 2⟩
theorem q5 : (symRun {} (pC 31 2) (pP 31) 60) = some q5.res := by rfl
abbrev q6.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x22) (.c 12#64))
  let e1 : E := (.bin .or e0 (.c 4#64))
  ⟨⟨{ RegFile.init with r5 := (.c 0x4900#64), r6 := e1 }, [(⟨none, 0x4968#64⟩, (.reg .x27)), (⟨none, 0x4960#64⟩, (.reg .x12)), (⟨none, 0x4938#64⟩, (.c 0#64)), (⟨none, 0x4930#64⟩, (.c 0#64)), (⟨none, 0x4908#64⟩, (.reg .x21)), (⟨none, 0x4900#64⟩, e1)], []⟩, (.c 0x42a0#64), .endOfCode, 10, 10⟩
theorem q6 : (symRun {} (pC 33 10) (pP 33) 60) = some q6.res := by rfl
abbrev q7.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.c 13#64) }, [(⟨(some (.reg .x5)), 144#64⟩, (.c 0#64)), (⟨(some (.reg .x5)), 120#64⟩, (.c 13#64)), (⟨(some (.reg .x5)), 112#64⟩, (.ld (.bin .add (.reg .x27) (.c 56#64))))], [.valid ⟨(some (.reg .x5)), 144#64⟩ 8, .valid ⟨(some (.reg .x5)), 120#64⟩ 8, .valid ⟨(some (.reg .x5)), 112#64⟩ 8, .valid ⟨(some (.reg .x27)), 56#64⟩ 8]⟩, (.c 0x42b4#64), .endOfCode, 5, 5⟩
theorem q7 : (symRun {} (pC 43 5) (pP 43) 60) = some q7.res := by rfl
abbrev q8.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.ld (.reg .x2)), r2 := (.bin .add (.reg .x2) (.c 48#64)), r20 := (.ld (.bin .add (.reg .x2) (.c 8#64))), r21 := (.ld (.bin .add (.reg .x2) (.c 16#64))), r22 := (.ld (.bin .add (.reg .x2) (.c 24#64))), r27 := (.ld (.bin .add (.reg .x2) (.c 32#64))) }, [], [.valid ⟨(some (.reg .x2)), 32#64⟩ 8, .valid ⟨(some (.reg .x2)), 24#64⟩ 8, .valid ⟨(some (.reg .x2)), 16#64⟩ 8, .valid ⟨(some (.reg .x2)), 8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0#64⟩ 8]⟩, (.c 0x2e90#64), .jump, 7, 7⟩
theorem q8 : (symRun {} (pC 48 7) (pP 48) 60) = some q8.res := by rfl
abbrev hc5.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.reg .x20), r11 := (.reg .x21), r12 := (.bin .divu (.reg .x22) (.c 12#64)), r13 := (.ld (.bin .add (.reg .x27) (.c 8#64))) }, [], [.valid ⟨(some (.reg .x27)), 8#64⟩ 8]⟩, (.c 0x2120#64), .jump, 6, 9⟩
theorem hc5 : (symRun {} (CODE_hs_coefs.take 6) SG_PC_hs_coefs 60) = some hc5.res := by rfl


theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h' => by
  have := congrArg BitVec.toNat h'; rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this

/-- Words written to one range. -/
theorem memOne {s t : MachineState} {lo hi : Nat} (hhi : hi < 2 ^ 64) (h : ∀ a : Word, (∀ n : Nat, lo ≤ n → n < hi → a ≠ BitVec.ofNat 64 n) → t.getMem a = s.getMem a) :
    MemEqOutside [(lo, hi)] s t := fun a ha => h a (by rintro n h1 h2 rfl; have := ha _ List.mem_cons_self; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only at this; omega)

theorem p_steps (i n : Nat) {r : Result} (h : symRun {} (pC i n) (pP i) 60 = some r) (hin : i + n ≤ CODE_hs_pre0.length) (s : MachineState)
    (hpc : s.pc = pP i) (ho : r.obligs s) : Steps Sign.image s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_hs_pre0 i n hin) s hpc ho

theorem ret_pP {i : Nat} (hi : i < 55) : pP i &&& ~~~1#64 = pP i := by
  apply bv_and_not_one_of_even; rw [pP, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp only [Sign.PC_CODE_hs_pre0, BitVec.toNat_ofNat]; omega

theorem xor1N {n : Nat} (h : n < 2 ^ 16) : BitVec.ofNat 64 n ^^^ 1#64 = BitVec.ofNat 64 (n ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (n := n) (by omega), bv_ofNat_toNat_of_lt (n := n ^^^ 1) (lt_trans (Nat.xor_lt_two_pow h (by decide)) (by decide))]; rfl

theorem ofNat_dec {n : Nat} (h : n + 1 < 2 ^ 64) : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 by decide, BitVec.add_zero]

theorem node_val {nd : Node} (h : InMerkle nd) : (nodeLo0 nd).toNat + (nodeLo1 nd).toNat * 2 ^ 64 = nd.toNat := by
  simp only [nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  simp only [InMerkle, MERKLE_RADIX, HI_A] at h
  omega

theorem hdr0 : ∀ lf < 1024, BitVec.ofNat 64 lf <<< 12 ||| 4#64 = BitVec.ofNat 64 (4 + lf * 2 ^ 12) := by decide +kernel

/-! ### The blocks -/

theorem q0_run {s : MachineState} {F : Nat} (hpc : s.pc = pP 0) (hF : F + 48 < 2 ^ 64) (h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 48)) :
    ∃ t, Steps Sign.image s 1 1 t ∧ t.pc = pP 1 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧ RegsPreserved [.x2] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, p_steps 0 1 q0 (by decide) s hpc (by simp [Result.obligs, q0.res, Oblig.all]), by simp only [Result.toState_pc, q0.res, E.eval] <;> decide, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all, Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, q0.res, h2]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem q1_run {s : MachineState} {F : Nat} (hpc : s.pc = pP 1) (hF8 : F % 8 = 0) (hFM : F + 48 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) :
    ∃ t, Steps Sign.image s 5 5 t ∧ t.pc = pP 6 ∧ t.getMem (BitVec.ofNat 64 F) = s.getReg .x1 ∧ t.getMem (BitVec.ofNat 64 (F + 8)) = s.getReg .x20 ∧
      t.getMem (BitVec.ofNat 64 (F + 16)) = s.getReg .x21 ∧ t.getMem (BitVec.ofNat 64 (F + 24)) = s.getReg .x22 ∧ t.getMem (BitVec.ofNat 64 (F + 32)) = s.getReg .x27 ∧
      RegsPreserved [] s t ∧ MemEqOutside [(F, F + 48)] s t := by
  have q : ∀ i j : Nat, i < 48 → j < 48 → i ≠ j → BitVec.ofNat 64 (F + i) ≠ BitVec.ofNat 64 (F + j) := fun i j hi hj h => ofNat_ne (by omega) (by omega) (by omega)
  have q0 : ∀ j : Nat, 0 < j → j < 48 → BitVec.ofNat 64 F ≠ BitVec.ofNat 64 (F + j) := fun j h0 hj => ofNat_ne (by omega) (by omega) (by omega)
  have qq : ∀ j : Nat, 0 < j → j < 48 → BitVec.ofNat 64 (F + j) ≠ BitVec.ofNat 64 F := fun j h0 hj => (q0 j h0 hj).symm
  refine ⟨_, p_steps 1 5 q1 (by decide) s hpc ?_, by simp only [Result.toState_pc, q1.res, E.eval] <;> decide, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _,
    memOne (by omega) fun a ha => ?_⟩
  all_goals simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all, Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, q1.res, h2]
  · exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  iterate 5 (· simp [q, q0, qq])
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)),
      if_neg (ha F (by omega) (by omega))]


theorem q2_run {s : MachineState} {pos lf : Nat} (hpc : s.pc = pP 6) (r0 : s.getMem (BitVec.ofNat 64 RODATA_LO) = BitVec.ofNat 64 9)
    (g0 : s.getMem 4320#64 = BitVec.ofNat 64 pos) (g1 : s.getMem 4328#64 = BitVec.ofNat 64 lf) (hp : pos < 2 ^ 40) :
    ∃ t, Steps Sign.image s 11 11 t ∧ t.pc = SG_PC_hs_coefs ∧ t.getReg .x1 = pP 17 ∧ t.getReg .x20 = BitVec.ofNat 64 (0 : Nat) ∧
      t.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 0) ∧ t.getReg .x21 = BitVec.ofNat 64 (pos / 512) ∧ t.getReg .x22 = BitVec.ofNat 64 (lf) ∧
      t.getReg .x14 = 0x6400#64 ∧ RegsPreserved [.x1, .x5, .x7, .x14, .x20, .x21, .x22, .x27] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, p_steps 6 11 q2 (by decide) s hpc (by simp [Result.obligs, q2.res, Oblig.all]), by simp only [Result.toState_pc, q2.res, E.eval] <;> decide, rfl, rfl, rfl, ?_, ?_, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all, Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, q2.res]
    have r0' : s.getMem 16775792#64 = 9#64 := r0
    rw [g0, r0', show (9#64 : Word).toNat % 64 = 9 from rfl, bv_shr_ofNat_eq _ _ (by omega)]; rfl
  · simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all, Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, q2.res]
    exact g1

theorem q3_run {s : MachineState} {tree lf : Nat} (hpc : s.pc = pP 17) (hlf : lf < 1024) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 0)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) 0) :
    ∃ t, Steps Sign.image s 10 10 t ∧ t.pc = Sign.PC_CODE_SG_ht_leaf ∧ t.getReg .x1 = pP 27 ∧ t.getReg .x10 = BitVec.ofNat 64 0 ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧
      t.getReg .x12 = BitVec.ofNat 64 (lf ^^^ 1) ∧ t.getReg .x13 = BitVec.ofNat 64 0 ∧ t.getReg .x14 = BitVec.ofNat 64 (htL 0) ∧ t.getReg .x15 = BitVec.ofNat 64 (htW 0 - 1) ∧
      t.getReg .x16 = 0x6400#64 ∧ RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have m3 := mv.L; have m4 := mv.w
  simp only [bv_ofNat_add] at m3 m4
  refine ⟨_, p_steps 17 10 q3 (by decide) s hpc ?_, by simp only [Result.toState_pc, q3.res, E.eval], rfl, rfl, rfl |>.trans h21, ?_, rfl, ?_, ?_, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all, Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, q3.res, h27]; exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all, Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, q3.res, h22]; exact xor1N (by omega)
  · simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all, Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, q3.res, h27, m3]
  · simp only [hR, Nat.mul_zero, Nat.add_zero, Nat.reduceAdd] at m4
    simp only [Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, q3.res, h27, hR, Nat.mul_zero, Nat.add_zero, bv_ofNat_add, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl,
      Nat.reduceAdd]
    rw [m4, show htW 0 = 53 + 1 from rfl, ofNat_dec (by omega)]

theorem q4_run {s : MachineState} {nd : Node} (hpc : s.pc = pP 27) (hn : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t, Steps Sign.image s 4 4 t ∧ t.pc = pP 31 ∧ NodeAt t ADDR_AUTH0 nd ∧ RegsPreserved [.x5] s t ∧ MemEqOutside [(0x1360, 0x1378)] s t := by
  refine ⟨_, p_steps 27 4 q4 (by decide) s hpc (by simp [Result.obligs, q4.res, Oblig.all]), by simp only [Result.toState_pc, q4.res, E.eval] <;> decide, ⟨?_, ?_, ?_⟩,
    SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  all_goals simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all, Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, q4.res, hn.1, hn.2.1, hn.2.2]
  iterate 3 (· first | rfl | simp [ADDR_AUTH0])
  · exact ((if_neg (ha 4976 (by decide) (by decide))).trans ((if_neg (ha 4968 (by decide) (by decide))).trans (if_neg (ha 4960 (by decide) (by decide)))))

theorem q5_run {s : MachineState} (hpc : s.pc = pP 31) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 0)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) 0) :
    ∃ t, Steps Sign.image s 2 2 t ∧ t.pc = Sign.PC_CODE_divmod_128_64 ∧ t.getReg .x1 = pP 33 ∧ t.getReg .x12 = BitVec.ofNat 64 (htCarryT 0) ∧
      RegsPreserved [.x1, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have m := mv.T
  simp only [bv_ofNat_add] at m
  refine ⟨_, p_steps 31 2 q5 (by decide) s hpc ?_, by simp only [Result.toState_pc, q5.res, E.eval], rfl, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all, Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, q5.res, h27]; exact accN0 (by unfold RODATA_LO; omega) (by unfold RODATA_LO; omega)
  · simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all, Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, q5.res, h27, m]

theorem q6_run {s : MachineState} {tree lf cr : Nat} (hpc : s.pc = pP 33) (hlf : lf < 1024) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h12 : s.getReg .x12 = BitVec.ofNat 64 cr) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 0)) :
    ∃ t, Steps Sign.image s 10 10 t ∧ t.pc = pP 43 ∧ t.getReg .x5 = BitVec.ofNat 64 ADDR_UB ∧ t.getMem (ubA 0) = BitVec.ofNat 64 (4 + lf * 2 ^ 12) ∧
      t.getMem (ubA 8) = BitVec.ofNat 64 tree ∧ t.getMem (ubA 48) = 0#64 ∧ t.getMem (ubA 56) = 0#64 ∧ t.getMem (ubA 96) = BitVec.ofNat 64 cr ∧
      t.getMem (ubA 104) = BitVec.ofNat 64 (RODATA_LO + 128 * 0) ∧ RegsPreserved [.x5, .x6] s t ∧ MemEqOutside [(ADDR_UB, ADDR_UB + 112)] s t := by
  refine ⟨_, p_steps 33 10 q6 (by decide) s hpc (by simp [Result.obligs, q6.res, Oblig.all]), by simp only [Result.toState_pc, q6.res, E.eval] <;> decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  all_goals simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all, Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, q6.res, h21, h22, h12, h27, ubA]
  all_goals simp only [ADDR_UB, Nat.reduceAdd, Nat.mul_zero, Nat.add_zero, show (12#64 : Word).toNat % 64 = 12 from rfl]
  · simp [hdr0 lf hlf]
  iterate 5 (· simp)
  · have hA : ADDR_UB = 18688 := rfl
    rw [if_neg (ha 18792 (by omega) (by omega)), if_neg (ha 18784 (by omega) (by omega)), if_neg (ha 18744 (by omega) (by omega)), if_neg (ha 18736 (by omega) (by omega)),
      if_neg (ha 18696 (by omega) (by omega)), if_neg (ha 18688 (by omega) (by omega))]

theorem q7_run {s : MachineState} (hpc : s.pc = pP 43) (h5 : s.getReg .x5 = BitVec.ofNat 64 ADDR_UB) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 0))
    (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) 0) :
    ∃ t, Steps Sign.image s 5 5 t ∧ t.pc = pP 48 ∧ t.getMem (ubA 112) = BitVec.ofNat 64 (mTop 4) ∧ t.getMem (ubA 120) = BitVec.ofNat 64 SKIP_K ∧
      t.getMem (ubA 144) = 0#64 ∧ RegsPreserved [.x6] s t ∧ MemEqOutside [(ADDR_UB + 112, ADDR_UB + 152)] s t := by
  have m := mv.cap
  simp only [bv_ofNat_add, if_pos] at m
  refine ⟨_, p_steps 43 5 q7 (by decide) s hpc ?_, by simp only [Result.toState_pc, q7.res, E.eval] <;> decide, ?_, ?_, ?_, SymState.regsPreserved rfl s _,
    memOne (by decide) fun a ha => ?_⟩
  have hR : RODATA_LO = 16775792 := rfl
  simp only [hR, Nat.mul_zero, Nat.add_zero, Nat.reduceAdd] at m h27
  all_goals simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all, Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, q7.res, h5, h27, m, ubA]
  all_goals simp only [ADDR_UB, Nat.reduceAdd]
  · exact ⟨accN0 (by decide) (by decide), accN0 (by decide) (by decide), accN0 (by decide) (by decide), accN0 (by decide) (by decide)⟩
  iterate 3 (· simp)
  · have hA : ADDR_UB = 18688 := rfl
    rw [if_neg (ha 18832 (by omega) (by omega)), if_neg (ha 18808 (by omega) (by omega)), if_neg (ha 18800 (by omega) (by omega))]

theorem q8_run {s : MachineState} {F : Nat} (hpc : s.pc = pP 48) (hF8 : F % 8 = 0) (hFM : F + 48 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) :
    ∃ t, Steps Sign.image s 7 7 t ∧ t.pc = Sign.PC_CODE_bgs_sign ∧ t.getReg .x2 = BitVec.ofNat 64 (F + 48) ∧ t.getReg .x1 = s.getMem (BitVec.ofNat 64 F) ∧
      t.getReg .x20 = s.getMem (BitVec.ofNat 64 (F + 8)) ∧ t.getReg .x21 = s.getMem (BitVec.ofNat 64 (F + 16)) ∧ t.getReg .x22 = s.getMem (BitVec.ofNat 64 (F + 24)) ∧
      t.getReg .x27 = s.getMem (BitVec.ofNat 64 (F + 32)) ∧ RegsPreserved [.x1, .x2, .x20, .x21, .x22, .x27] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, p_steps 48 7 q8 (by decide) s hpc ?_, by simp only [Result.toState_pc, q8.res, E.eval] <;> decide, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩
  all_goals simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all, Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, q8.res, h2]
  exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩


/-- The six words of `hs_coefs`, before the field routine (as `HtS.b8_run`). -/
theorem b8_run {s : MachineState} {l tree lf : Nat} (hpc : s.pc = SG_PC_hs_coefs) (hl : l < 4) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, Steps Sign.image s 6 9 t ∧ t.pc = Sign.PC_CODE_mulmod + FIELD_coefs ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧
      t.getReg .x12 = BitVec.ofNat 64 (lf / 12) ∧ t.getReg .x13 = BitVec.ofNat 64 (htN l) ∧
      RegsPreserved [.x10, .x11, .x12, .x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have hc : CodeAt Sign.image SG_PC_hs_coefs (CODE_hs_coefs.take 6) := by have := CodeAt.sub codeAt_SG_hs_coefs 0 6 (by decide); simpa using this
  have m1 := mv.n
  simp only [bv_ofNat_add] at m1
  refine ⟨_, symRun_sound hc5 hc s hpc ?_, by simp only [Result.toState_pc, hc5.res, E.eval] <;> decide, rfl |>.trans h20, rfl |>.trans h21, ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all, Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, hc5.res, h27]; exact accN0 (by omega) (by omega)
  · simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all, Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, hc5.res, h22]; exact rv64_divu_ofNat lf 12 (by omega) (by decide) (by decide)
  · simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all, Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, hc5.res, h27, m1]


end Alias29.Images.FieldTree.Pre
