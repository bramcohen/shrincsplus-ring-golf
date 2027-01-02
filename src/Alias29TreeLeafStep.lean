import Alias29TreeLeafBase
/- Adapted from 2756 Match/Machine/TreeLeafField and S2795/Machine helpers. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pk (hashBufRange writeHash_getMem_ne writeHash_getMem_words writeHash_regsPreserved)
open Alias29.Images.Tree (htN below_sp coefBufA coefBufB)
open Alias29.Images.Tree (shl_ofNat)
def lfB : List (BitVec 32) := (CODE_ht_leaf_s1.drop 0).take 6
def lfC : List (BitVec 32) := (CODE_ht_leaf_s1.drop 6).take 12
def lfE : List (BitVec 32) := (CODE_ht_leaf_s3.drop 0).take 1
def lfG : List (BitVec 32) := (CODE_ht_leaf_s3.drop 1).take 4
abbrev lfBSym.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x27) (.c 28#64))
  ⟨⟨{ RegFile.init with r5 := e0, r13 := (.bin .or (.bin .or (.bin .sll (.reg .x8) (.c 12#64)) (.bin .sll (.reg .x18) (.c 16#64))) e0) }, [], []⟩, (.ite .eq (.reg .x19) (.c 0#64) (.c 0x107c#64) (.c 0x1018#64)), .branch, 6, 6⟩
theorem lfBSym : (symRun {} lfB 0x1000#64 30) = some lfBSym.res := by rfl
abbrev lfCSym.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x27) (.c 3#64))
  let e1 : E := (.bin .add e0 (.c 0x1260#64))
  let e2 : E := (.ld e1)
  let e3 : E := (.bin .sub (.reg .x21) e2)
  ⟨⟨{ RegFile.init with r5 := e1, r6 := e0, r7 := e2, r14 := (.reg .x9), r15 := (.c 0#64), r16 := e3, r17 := (.c 0#64) }, [(⟨(some (.reg .x2)), 120#64⟩, e3), (⟨(some (.reg .x2)), 112#64⟩, e2), (⟨(some (.reg .x2)), 104#64⟩, (.reg .x13))], [.valid ⟨(some (.reg .x2)), 120#64⟩ 8, .valid ⟨(some (.reg .x2)), 112#64⟩ 8, .ne ⟨(some e0), 0x1260#64⟩ ⟨(some (.reg .x2)), 104#64⟩, .valid ⟨(some e0), 0x1260#64⟩ 8, .valid ⟨(some (.reg .x2)), 104#64⟩ 8]⟩, (.c 0x1030#64), .endOfCode, 12, 12⟩
theorem lfCSym : (symRun { noAlias := true } lfC 0x1000#64 30) = some lfCSym.res := by rfl
abbrev lfDSym.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x27) (.c 5#64))
  let e1 : E := (.bin .add (.reg .x19) e0)
  ⟨⟨{ RegFile.init with r5 := e1, r6 := e0, r13 := (.ld (.bin .add (.reg .x2) (.c 104#64))), r14 := (.reg .x9), r15 := (.ld (.bin .add (.reg .x2) (.c 120#64))), r16 := (.ld (.bin .add (.reg .x2) (.c 112#64))), r17 := (.c 0#64) }, [(⟨(some e1), 16#64⟩, (.reg .x12)), (⟨(some e1), 8#64⟩, (.reg .x11)), (⟨(some e1), 0#64⟩, (.reg .x10))], [.ne ⟨(some (.reg .x2)), 112#64⟩ ⟨(some e1), 0#64⟩, .ne ⟨(some (.reg .x2)), 112#64⟩ ⟨(some e1), 8#64⟩, .ne ⟨(some (.reg .x2)), 112#64⟩ ⟨(some e1), 16#64⟩, .valid ⟨(some (.reg .x2)), 112#64⟩ 8, .ne ⟨(some (.reg .x2)), 120#64⟩ ⟨(some e1), 0#64⟩, .ne ⟨(some (.reg .x2)), 120#64⟩ ⟨(some e1), 8#64⟩, .ne ⟨(some (.reg .x2)), 120#64⟩ ⟨(some e1), 16#64⟩, .valid ⟨(some (.reg .x2)), 120#64⟩ 8, .ne ⟨(some (.reg .x2)), 104#64⟩ ⟨(some e1), 0#64⟩, .ne ⟨(some (.reg .x2)), 104#64⟩ ⟨(some e1), 8#64⟩, .ne ⟨(some (.reg .x2)), 104#64⟩ ⟨(some e1), 16#64⟩, .valid ⟨(some (.reg .x2)), 104#64⟩ 8, .valid ⟨(some e1), 16#64⟩ 8, .valid ⟨(some e1), 8#64⟩ 8, .valid ⟨(some e1), 0#64⟩ 8]⟩, (.c 0x1028#64), .endOfCode, 10, 10⟩
theorem lfDSym : (symRun { noAlias := true } CODE_ht_leaf_s2 0x1000#64 30) = some lfDSym.res := by rfl
abbrev lfESym.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.c 0x1018#64), .jump, 1, 1⟩
theorem lfESym : (symRun {} lfE 0x1000#64 30) = some lfESym.res := by rfl
abbrev lfGSym.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r14 := (.reg .x9), r15 := (.c 0#64), r16 := (.reg .x21), r17 := (.c 0#64) }, [], []⟩, (.c 0x1010#64), .endOfCode, 4, 4⟩
theorem lfGSym : (symRun {} lfG 0x1000#64 30) = some lfGSym.res := by rfl
structure LeafRegs (t : MachineState) (F l tree lf sv : Nat) (cb : Word) (c : Nat) : Prop where
  r2 : t.getReg .x2 = BitVec.ofNat 64 F
  r8 : t.getReg .x8 = BitVec.ofNat 64 l
  r9 : t.getReg .x9 = BitVec.ofNat 64 tree
  r18 : t.getReg .x18 = BitVec.ofNat 64 lf
  r19 : t.getReg .x19 = BitVec.ofNat 64 sv
  r20 : t.getReg .x20 = BitVec.ofNat 64 (htL l)
  r21 : t.getReg .x21 = BitVec.ofNat 64 (htW l - 1)
  r22 : t.getReg .x22 = cb
  r27 : t.getReg .x27 = BitVec.ofNat 64 c

theorem LeafRegs.keep {s t : MachineState} {F l tree lf sv : Nat} {cb : Word} {c : Nat} (h : LeafRegs s F l tree lf sv cb c)
    (hr : RegsPreserved callerClob s t) : LeafRegs t F l tree lf sv cb c :=
  ⟨(hr _ (by decide)).trans h.r2, (hr _ (by decide)).trans h.r8, (hr _ (by decide)).trans h.r9, (hr _ (by decide)).trans h.r18,
    (hr _ (by decide)).trans h.r19, (hr _ (by decide)).trans h.r20, (hr _ (by decide)).trans h.r21, (hr _ (by decide)).trans h.r22,
    (hr _ (by decide)).trans h.r27⟩

def lfArg : List (BitVec 32) := (CODE_ht_leaf.drop 26).take 7
abbrev lfArgSym.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 22#64), r10 := (.bin .add (.bin .add (.bin .mul (.bin .remu (.reg .x18) (.c 12#64)) (.c 22#64)) (.reg .x27)) (.c 1#64)), r11 := (.reg .x22) }, [], []⟩, (.c 0x101c#64), .endOfCode, 7, 13⟩
theorem lfArgSym : (symRun {} lfArg 0x1000#64 30) = some lfArgSym.res := by rfl
abbrev lfNextSym.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x12) (.reg .x27))
  let e1 : E := (.bin .sll (.reg .x27) (.c 4#64))
  let e2 : E := (.bin .add (.reg .x27) (.c 1#64))
  ⟨⟨{ RegFile.init with r5 := e0, r6 := (.bin .add e1 (.c 0x1610#64)), r24 := (.bin .or (.reg .x24) e0), r27 := e2 }, [(⟨(some e1), 0x1618#64⟩, (.reg .x11)), (⟨(some e1), 0x1610#64⟩, (.reg .x10))], [.valid ⟨(some e1), 0x1618#64⟩ 8, .valid ⟨(some e1), 0x1610#64⟩ 8]⟩, (.ite .ltu e2 (.reg .x20) (.c 0xf50#64) (.c 0x1028#64)), .branch, 10, 10⟩
theorem lfNextSym : (symRun {} (leafC4.take 10) 0x1000#64 30) = some lfNextSym.res := by rfl

section
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {F l tree lf sv : Nat} {cb : Word} {c : Nat}
include hT

/-- Argument of `poly_at`. -/
theorem lfA_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x68#64) (h : LeafRegs s F l tree lf sv cb c) (hlf : lf < 4096) (hc : c < 22) :
    ∃ t, Steps image s 7 13 t ∧ t.pc = T.ht_leaf + 0x84#64 ∧ RegsPreserved callerClob s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 (L_MAX * (lf % 12) + c + 1) ∧ t.getReg .x11 = cb := by
  refine ⟨_, symRun_reloc lfArgSym rfl (piece (off' := 0x68#64) hT.ht_leaf_s0 26 7 (by decide) rfl) s hpc (by simp [Result.obligs, lfArgSym.res, Oblig.all]),
    bv_reloc_off _ _ _ _ (by simp [lfArgSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, h.r22⟩
  simp only [SymState.toState_getReg, lfArgSym.res, RegFile.get, E.eval, BinOp.eval, h.r18, h.r27]
  have e : rv64_remu (BitVec.ofNat 64 lf) 12#64 = BitVec.ofNat 64 (lf % 12) :=
    Tree.rv64_remu_ofNat lf 12 (by omega) (by decide) (by decide)
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, L_MAX]
  omega

/-- Chain address, and the branch on `sv`. -/
theorem lfB_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x88#64) (h : LeafRegs s F l tree lf sv cb c) (hl : l < 4) (hlf : lf < 4096) (hc : c < 22)
    (hsv : sv < 2 ^ 64) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = T.ht_leaf + (if sv = 0 then 0x104#64 else 0xa0#64) ∧ RegsPreserved [.x5, .x13] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 := by
  refine ⟨_, symRun_reloc lfBSym rfl (piece (off' := 0x88#64) hT.ht_leaf_s1 0 6 (by decide) rfl) s hpc (by simp [Result.obligs, lfBSym.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_⟩
  · simp only [SymState.toState_pc, lfBSym.res, E.eval, CmpOp.eval, h.r19]
    by_cases h0 : sv = 0
    · subst h0; exact bv_reloc_off _ _ _ _ rfl
    · have : (BitVec.ofNat 64 sv == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro e; have := congrArg BitVec.toNat e; rw [BitVec.toNat_ofNat] at this; simp at this; omega
      simp only [this, h0, if_false, Bool.false_eq_true]
      exact bv_reloc_off _ _ _ _ rfl
  · simp only [SymState.toState_getReg, lfBSym.res, RegFile.get, E.eval, BinOp.eval, h.r8, h.r18, h.r27]
    exact packHdr0_fHt l lf c (by omega) hlf (by omega)

/-- Arguments of the first part of an opened chain. -/
theorem lfC_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0xa0#64) (h : LeafRegs s F l tree lf sv cb c) (hc : c < 22)
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (d : Nat) (hd : d ≤ htW l - 1) (hw : htW l ≤ 55)
    (hdig : s.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)) = BitVec.ofNat 64 d) :
    ∃ t, Steps image s 12 12 t ∧ t.pc = T.ht_leaf + 0xd0#64 ∧ RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x17] s t ∧
      MemEqOutside [(F + 104, F + 128)] s t ∧ t.getReg .x14 = BitVec.ofNat 64 tree ∧ t.getReg .x15 = BitVec.ofNat 64 0 ∧
      t.getReg .x16 = BitVec.ofNat 64 (htW l - 1 - d) ∧ t.getReg .x17 = 0#64 ∧ t.getMem (BitVec.ofNat 64 (F + 104)) = s.getReg .x13 ∧
      t.getMem (BitVec.ofNat 64 (F + 112)) = BitVec.ofNat 64 d ∧ t.getMem (BitVec.ofNat 64 (F + 120)) = BitVec.ofNat 64 (htW l - 1 - d) := by
  have e1 : (BitVec.ofNat 64 c <<< 3 + 4704#64 : Word) = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) := by
    rw [shl_ofNat, BitVec.add_comm, Nat.mul_comm c]; rfl
  have e2 : (BitVec.ofNat 64 (htW l - 1) - BitVec.ofNat 64 d : Word) = BitVec.ofNat 64 (htW l - 1 - d) := (bv_ofNat_sub hd (by omega))
  have hs : (3#64 : Word).toNat % 64 = 3 := rfl
  refine ⟨_, symRun_reloc lfCSym rfl (piece (off' := 0xa0#64) hT.ht_leaf_s1 6 12 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [lfCSym.res, E.eval]), SymState.regsPreserved rfl s _, ?_, h.r9, rfl, ?_, rfl, ?_, ?_, ?_⟩
  · simp only [Result.obligs, lfCSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h.r2, h.r27]
    unfold MEMORY_BYTES at hFhi
    ((repeat' with_reducible apply And.intro); all_goals first | exact True.intro | (apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] <;> omega) | (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega))
  · apply Pk.SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfCSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    unfold MEMORY_BYTES at hFhi
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, h.r2] <;> rintro rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at ha' <;> omega
  · simp only [SymState.toState_getReg, lfCSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, h.r27, hs, e1, hdig, e2]
  all_goals
    simp only [SymState.toState_getMem, lfCSym.res, memEval, Addr.eval, E.eval, BinOp.eval, h.r2, h.r21, h.r27, hs, e1, hdig, e2]
    ((repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega))); try rfl)

/-- Save the opened value, then the arguments of the rest of the chain. -/
theorem lfD_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0xd4#64) (h : LeafRegs s F l tree lf sv cb c) (hc : c < 22)
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x4000) :
    ∃ t, Steps image s 10 10 t ∧ t.pc = T.ht_leaf + 0xfc#64 ∧ RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17] s t ∧
      MemEqOutside [(sv + 32 * c, sv + 32 * c + 32)] s t ∧ t.getReg .x13 = s.getMem (BitVec.ofNat 64 (F + 104)) ∧ t.getReg .x14 = BitVec.ofNat 64 tree ∧
      t.getReg .x15 = s.getMem (BitVec.ofNat 64 (F + 120)) ∧ t.getReg .x16 = s.getMem (BitVec.ofNat 64 (F + 112)) ∧ t.getReg .x17 = 0#64 ∧
      t.getMem (BitVec.ofNat 64 (sv + 32 * c)) = s.getReg .x10 ∧ t.getMem (BitVec.ofNat 64 (sv + 32 * c) + 8#64) = s.getReg .x11 ∧
      t.getMem (BitVec.ofNat 64 (sv + 32 * c) + 16#64) = s.getReg .x12 := by
  have e1 : (BitVec.ofNat 64 sv + BitVec.ofNat 64 c <<< 5 : Word) = BitVec.ofNat 64 (sv + 32 * c) := by
    rw [shl_ofNat, ← BitVec.ofNat_add, Nat.mul_comm c]; rfl
  have hs : (5#64 : Word).toNat % 64 = 5 := rfl
  refine ⟨_, symRun_reloc lfDSym rfl hT.ht_leaf_s2 s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [lfDSym.res, E.eval]), SymState.regsPreserved rfl s _, ?_, ?_, h.r9, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · simp only [Result.obligs, lfDSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h.r2, h.r27, h.r19, hs, e1]
    unfold MEMORY_BYTES at hFhi
    ((repeat' with_reducible apply And.intro); all_goals first | exact True.intro | (apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] <;> omega) | (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega))
  · apply Pk.SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfDSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h.r19, h.r27, hs, e1] <;> rintro rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at ha' <;> omega
  all_goals simp only [SymState.toState_getReg, SymState.toState_getMem, lfDSym.res, RegFile.get, memEval, Addr.eval, E.eval, BinOp.eval, h.r2,
    h.r19, h.r27, hs, e1, BitVec.ofNat_add, BitVec.add_zero]
  all_goals ((repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega))); try rfl)

theorem lfE_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x100#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = T.ht_leaf + 0x118#64 ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, symRun_reloc lfESym rfl (piece (off' := 0x100#64) hT.ht_leaf_s3 0 1 (by decide) rfl) s hpc (by simp [Result.obligs, lfESym.res, Oblig.all]),
    bv_reloc_off _ _ _ _ (by simp [lfESym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-- Arguments of a whole chain. -/
theorem lfG_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x104#64) (h : LeafRegs s F l tree lf sv cb c) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = T.ht_leaf + 0x114#64 ∧ RegsPreserved [.x14, .x15, .x16, .x17] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x14 = BitVec.ofNat 64 tree ∧ t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 (htW l - 1) ∧ t.getReg .x17 = 0#64 :=
  ⟨_, symRun_reloc lfGSym rfl (piece (off' := 0x104#64) hT.ht_leaf_s3 1 4 (by decide) rfl) s hpc (by simp [Result.obligs, lfGSym.res, Oblig.all]),
    bv_reloc_off _ _ _ _ (by simp [lfGSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r9, rfl, h.r21, rfl⟩

/-- Store the end of a chain, next round. -/
theorem lfH_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x118#64) (h : LeafRegs s F l tree lf sv cb c) (hc : c < htL l) (hL : htL l ≤ 22) :
    ∃ t, Steps image s 10 10 t ∧ t.pc = T.ht_leaf + (if c + 1 < htL l then 0x68#64 else 0x140#64) ∧ RegsPreserved [.x5, .x6, .x24, .x27] s t ∧
      MemEqOutside [(0x1610 + 16 * c, 0x1620 + 16 * c)] s t ∧ t.getReg .x27 = BitVec.ofNat 64 (c + 1) ∧
      t.getReg .x24 = s.getReg .x24 ||| (s.getReg .x12 <<< c) ∧
      t.getMem (BitVec.ofNat 64 (0x1610 + 16 * c)) = s.getReg .x10 ∧ t.getMem (BitVec.ofNat 64 (0x1618 + 16 * c)) = s.getReg .x11 := by
  have e1 : (BitVec.ofNat 64 c <<< 4 + 5648#64 : Word) = BitVec.ofNat 64 (0x1610 + 16 * c) := by
    rw [shl_ofNat, BitVec.add_comm, Nat.mul_comm c, BitVec.ofNat_add]; rfl
  have e2 : (BitVec.ofNat 64 c <<< 4 + 5656#64 : Word) = BitVec.ofNat 64 (0x1618 + 16 * c) := by
    rw [shl_ofNat, BitVec.add_comm, Nat.mul_comm c, BitVec.ofNat_add]; rfl
  have e3 : (BitVec.ofNat 64 c).toNat % 64 = c := by rw [BitVec.toNat_ofNat]; omega
  have e4 : (BitVec.ofNat 64 c + 1#64 : Word) = BitVec.ofNat 64 (c + 1) := (BitVec.ofNat_add _ _).symm
  have hs : (4#64 : Word).toNat % 64 = 4 := rfl
  refine ⟨_, symRun_reloc lfNextSym rfl (piece (off' := 0x118#64) hT.ht_leaf_s4 0 10 (by decide) rfl) s hpc ?_,
    ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.obligs, lfNextSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h.r27, hs, e1, e2]
    ((repeat' with_reducible apply And.intro); all_goals first | exact True.intro | (apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] <;> omega) | (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega))
  · simp only [SymState.toState_pc, lfNextSym.res, E.eval, CmpOp.eval, BinOp.eval, h.r27, h.r20, e4]
    have : (BitVec.ofNat 64 (c + 1)).ult (BitVec.ofNat 64 (htL l)) = decide (c + 1 < htL l) := by
      rw [Pk.bv_ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [this]
    by_cases h0 : c + 1 < htL l <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> exact bv_reloc_off _ _ _ _ rfl
  · apply Pk.SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfNextSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h.r27, hs, e1, e2] <;> rintro rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at ha' <;> omega
  · exact (congrArg (· + 1#64) h.r27).trans e4
  · simp only [SymState.toState_getReg, lfNextSym.res, RegFile.get, E.eval, BinOp.eval, h.r27, e3]
  all_goals
    simp only [SymState.toState_getMem, lfNextSym.res, memEval, Addr.eval, E.eval, BinOp.eval, h.r27, hs, e1, e2]
    ((repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega))); try rfl)

end

#print axioms lfH_spec

end Alias29.Images.FieldTree
