import Alias29TreeBlocks
/- Adapted from 2756 Match/Machine/TreeAll and S2795/Machine helpers. -/
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 6400
set_option linter.unusedSimpArgs false



theorem shl_ofNat (n k : Nat) : (BitVec.ofNat 64 n <<< k : Word) = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

/-- Addresses below the old stack pointer, without arithmetic on numbers near `2 ^ 64`. -/
theorem below_sp (F n m k : Nat) (h : n + m = 2 ^ 64 + k) : (BitVec.ofNat 64 (F + n) + BitVec.ofNat 64 m : Word) = BitVec.ofNat 64 (F + k) := by
  apply BitVec.eq_of_toNat_eq
  rw [← BitVec.ofNat_add, Nat.add_assoc, h, Nat.add_left_comm, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_left]
theorem rv64_remu_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb0 : 0 < b) (hb : b < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a % b) := by
  have hne : BitVec.ofNat 64 b ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt hb] at this; simp at this; omega
  apply BitVec.eq_of_toNat_eq
  rw [rv64_remu_toNat _ _ hne, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb,
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ hb0) hb)]


abbrev coefBufA : Word := 0x5c00#64
abbrev coefBufB : Word := 0x6000#64
def htHeight (l : Nat) := if l=1 then 10 else 9
def htN : Nat → Nat | 0 => 512 | 1 => 992 | 2 => 512 | _ => 412
def htDeep : Nat → Nat | 0 => 512 | 1 => 960 | 2 => 512 | _ => 312
def shallow (l lf : Nat) : Nat := if htDeep l ≤ lf then 1 else 0
def leafIdx (l lf : Nat) : Nat := if htDeep l ≤ lf then htDeep l / 2 + (lf - htDeep l) else lf
def slotA (i : Nat) := 9664 + 32*i
def htChainOff : Nat → Nat | 0 => 0 | 1 => 21 | 2 => 43 | 3 => 64 | _ => 86
structure TreeRegs (t : MachineState) (F l tree H M : Nat) (pr op : Word) (i : Nat) : Prop where
  r2 : t.getReg .x2 = BitVec.ofNat 64 F
  r8 : t.getReg .x8 = BitVec.ofNat 64 l
  r9 : t.getReg .x9 = BitVec.ofNat 64 tree
  r18 : t.getReg .x18 = BitVec.ofNat 64 H
  r19 : t.getReg .x19 = pr
  r20 : t.getReg .x20 = op
  r21 : t.getReg .x21 = BitVec.ofNat 64 M
  r22 : t.getReg .x22 = BitVec.ofNat 64 i

theorem TreeRegs.keep {s t : MachineState} {F l tree H M : Nat} {pr op : Word} {i : Nat} (h : TreeRegs s F l tree H M pr op i)
    {cl : List Reg} (hr : RegsPreserved cl s t) (hc : ∀ r ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22], r ∉ cl) : TreeRegs t F l tree H M pr op i := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
  exact ⟨(hr _ h1).trans h.r2, (hr _ h2).trans h.r8, (hr _ h3).trans h.r9, (hr _ h4).trans h.r18, (hr _ h5).trans h.r19, (hr _ h6).trans h.r20,
    (hr _ h7).trans h.r21, (hr _ h8).trans h.r22⟩

/-- The entries of the metadata row that `ht_tree` reads. -/
structure MetaR (t : MachineState) (M l : Nat) : Prop where
  m0 : t.getMem (BitVec.ofNat 64 M) = BitVec.ofNat 64 (htHeight l)
  m8 : t.getMem (BitVec.ofNat 64 M + 8#64) = BitVec.ofNat 64 (htN l)
  m24 : t.getMem (BitVec.ofNat 64 M + 24#64) = BitVec.ofNat 64 (htL l)
  m32 : t.getMem (BitVec.ofNat 64 M + 32#64) = BitVec.ofNat 64 (htW l)
  m104 : t.getMem (BitVec.ofNat 64 M + 104#64) = BitVec.ofNat 64 (htDeep l)
  m112 : t.getMem (BitVec.ofNat 64 M + 112#64) = BitVec.ofNat 64 (slotA (1 + htChainOff l))

theorem shr_ofNat (n k : Nat) (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n >>> k : Word) = BitVec.ofNat 64 (n / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => by
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [Pk.bv_ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

section
variable (m : Mode) {F l tree H M : Nat} {pr op : Word} {i : Nat}


theorem trA_spec (s : MachineState) (hpc : s.pc = m.base + 0x50#64) (h : TreeRegs s F l tree H M pr op i) (hi : i < 2 ^ 64) :
    ∃ t, Steps m.image s 3 6 t ∧ t.pc = m.base + (if i % 12 = 0 then 0x5c#64 else 0x84#64) ∧ RegsPreserved [.x5, .x6] s t ∧ t.getReg .x6 = 12#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_reloc b20 rfl (CodeAt_sub (code m) 20 3 (by decide)) s hpc (by simp [Result.obligs, b20.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, rfl, SymState.memEq_of_nil rfl s _⟩
  simp only [SymState.toState_pc, b20.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, rv64_remu_ofNat i 12 hi (by decide) (by decide)]
  by_cases h0 : i % 12 = 0
  · rw [h0]; exact bv_reloc_off _ _ _ _ rfl
  · have : (BitVec.ofNat 64 (i % 12) != 0#64) = true := bne_iff_ne.mpr (ofNat_ne (by omega) (by omega) h0)
    rw [this, if_neg h0]; exact bv_reloc_off _ _ _ _ rfl

theorem trB_spec (s : MachineState) (hpc : s.pc = m.base + 0x5c#64) (h : TreeRegs s F l tree H M pr op i) (hi : i < 2 ^ 64) (h6 : s.getReg .x6 = 12#64) :
    ∃ t, Steps m.image s 4 10 t ∧ t.pc = m.base + (if BitVec.ofNat 64 (i / 12) = rv64_divu pr 12#64 then 0x84#64 else 0x6c#64) ∧ RegsPreserved [.x5, .x12, .x23] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x12 = BitVec.ofNat 64 (i / 12) ∧ t.getReg .x23 = coefBufB := by
  have e : rv64_divu (BitVec.ofNat 64 i) 12#64 = BitVec.ofNat 64 (i / 12) :=
    rv64_divu_ofNat i 12 hi (by decide) (by decide)
  refine ⟨_, symRun_reloc b23 rfl (CodeAt_sub (code m) 23 4 (by decide)) s hpc (by simp [Result.obligs, b23.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, rfl⟩
  · simp only [SymState.toState_pc, b23.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, h.r19, h6, e]
    by_cases h0 : BitVec.ofNat 64 (i / 12) = rv64_divu pr 12#64
    · rw [if_pos h0, if_pos (beq_iff_eq.mpr h0)]; exact bv_reloc_off _ _ _ _ rfl
    · rw [if_neg h0, if_neg (fun h => h0 (beq_iff_eq.mp h))]; exact bv_reloc_off _ _ _ _ rfl
  · simp only [SymState.toState_getReg, b23.res, RegFile.get, E.eval, BinOp.eval, h.r22, h6, e]

theorem trC_spec (s : MachineState) (hpc : s.pc = m.base + 0x6c#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) (h23 : s.getReg .x23 = coefBufB) :
    ∃ t, Steps m.image s 5 5 t ∧ t.pc = m.base + 0x80#64 ∧ RegsPreserved [.x10, .x11, .x13, .x14, .x23] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧ t.getReg .x13 = BitVec.ofNat 64 (htN l) ∧
      t.getReg .x14 = coefBufA ∧ t.getReg .x23 = coefBufA := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_reloc b27 rfl (CodeAt_sub (code m) 27 5 (by decide)) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [b27.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r8, h.r9, ?_, ?_, ?_⟩
  · simp only [Result.obligs, b27.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r21]
    (
      repeat' with_reducible apply And.intro
      all_goals first
        | exact True.intro
        | (apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] <;> omega)
        | (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega))
  · simp only [SymState.toState_getReg, b27.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m8]
  all_goals
    simp only [SymState.toState_getReg, b27.res, RegFile.get, E.eval, BinOp.eval, h23]
    decide

theorem trD_spec (s : MachineState) (hpc : s.pc = m.base + 0x84#64) (h : TreeRegs s F l tree H M pr op i) :
    ∃ t, Steps m.image s 1 1 t ∧ t.pc = m.base + (if BitVec.ofNat 64 i = pr then 0x88#64 else 0xa0#64) ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_reloc b33 rfl (CodeAt_sub (code m) 33 1 (by decide)) s hpc (by simp [Result.obligs, b33.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [SymState.toState_pc, b33.res, E.eval, CmpOp.eval, h.r22, h.r19]
  by_cases h0 : BitVec.ofNat 64 i = pr
  · rw [if_pos h0, if_neg (fun h => bne_iff_ne.mp h h0)]; exact bv_reloc_off _ _ _ _ rfl
  · rw [if_neg h0, if_pos (bne_iff_ne.mpr h0)]; exact bv_reloc_off _ _ _ _ rfl

theorem trF_spec (s : MachineState) (hpc : s.pc = m.base + 0xa0#64) (h : TreeRegs s F l tree H M pr op i) :
    ∃ t, Steps m.image s 2 2 t ∧ t.pc = m.base + (if BitVec.ofNat 64 i = op then 0xa8#64 else 0xac#64) ∧ RegsPreserved [.x13] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x13 = BitVec.ofNat 64 0 := by
  refine ⟨_, symRun_reloc b40 rfl (CodeAt_sub (code m) 40 2 (by decide)) s hpc (by simp [Result.obligs, b40.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, rfl⟩
  simp only [SymState.toState_pc, b40.res, E.eval, CmpOp.eval, h.r22, h.r20]
  by_cases h0 : BitVec.ofNat 64 i = op
  · rw [if_pos h0, if_neg (fun h => bne_iff_ne.mp h h0)]; exact bv_reloc_off _ _ _ _ rfl
  · rw [if_neg h0, if_pos (bne_iff_ne.mpr h0)]; exact bv_reloc_off _ _ _ _ rfl

theorem trH_spec (s : MachineState) (hpc : s.pc = m.base + 0xac#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l) (hl : l < 4)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, Steps m.image s 7 7 t ∧ t.pc = m.base + 0xc8#64 ∧ RegsPreserved [.x10, .x11, .x12, .x14, .x15, .x16] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧ t.getReg .x12 = BitVec.ofNat 64 i ∧ t.getReg .x14 = BitVec.ofNat 64 (htL l) ∧
      t.getReg .x15 = BitVec.ofNat 64 (htW l - 1) ∧ t.getReg .x16 = s.getReg .x23 := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_reloc b43 rfl (CodeAt_sub (code m) 43 7 (by decide)) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [b43.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r8, h.r9, h.r22, ?_, ?_, rfl⟩
  · simp only [Result.obligs, b43.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r21]
    (
      repeat' with_reducible apply And.intro
      all_goals first
        | exact True.intro
        | (apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] <;> omega)
        | (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega))
  · simp only [SymState.toState_getReg, b43.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m24]
  · simp only [SymState.toState_getReg, b43.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m32]
    interval_cases l <;> decide

theorem trR_spec (s : MachineState) (hpc : s.pc = m.base + 0xcc#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, Steps m.image s 5 5 t ∧ t.pc = m.base + 0xe0#64 ∧ RegsPreserved [.x10, .x11, .x13, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 i ∧ t.getReg .x11 = BitVec.ofNat 64 (htDeep l) ∧ t.getReg .x13 = s.getReg .x10 ∧ t.getReg .x14 = s.getReg .x11 ∧
      t.getReg .x15 = s.getReg .x12 := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_reloc b51 rfl (CodeAt_sub (code m) 51 5 (by decide)) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [b51.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r22, ?_, rfl, rfl, rfl⟩
  · simp only [Result.obligs, b51.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r21]
    (
      repeat' with_reducible apply And.intro
      all_goals first
        | exact True.intro
        | (apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] <;> omega)
        | (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega))
  · simp only [SymState.toState_getReg, b51.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m104]

/-- Heap slot of leaf `i`. -/
def leafSlot (l i : Nat) : Nat := 2 ^ (htHeight l - shallow l i) + leafIdx l i

theorem trS_spec (s : MachineState) (hpc : s.pc = m.base + 0xe4#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : 0x200000 ≤ M) (hMhi : M + 128 ≤ MEMORY_BYTES) (hH8 : H % 8 = 0) (hH : H + 0x10000 ≤ 0x200000) (hq : leafSlot l i < 2048)
    (hhb : htHeight l ≤ 10) (hh : shallow l i ≤ htHeight l) (hi : i < 1000) (hN : htN l ≤ 992)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (leafIdx l i)) (h11 : s.getReg .x11 = BitVec.ofNat 64 (shallow l i)) :
    ∃ t, Steps m.image s 13 13 t ∧ t.pc = m.base + (if i + 1 < htN l then 0x50#64 else 0x118#64) ∧ RegsPreserved [.x5, .x6, .x22] s t ∧
      MemEqOutside [(H + 32 * leafSlot l i, H + 32 * leafSlot l i + 32)] s t ∧ t.getReg .x22 = BitVec.ofNat 64 (i + 1) ∧
      t.getMem (BitVec.ofNat 64 (H + 32 * leafSlot l i)) = s.getReg .x13 ∧ t.getMem (BitVec.ofNat 64 (H + 32 * leafSlot l i) + 8#64) = s.getReg .x14 ∧
      t.getMem (BitVec.ofNat 64 (H + 32 * leafSlot l i) + 16#64) = s.getReg .x15 := by
  unfold MEMORY_BYTES at hMhi
  have e1 : (1#64 <<< ((BitVec.ofNat 64 (htHeight l) - BitVec.ofNat 64 (shallow l i) : Word).toNat % 64) : Word) = BitVec.ofNat 64 (2 ^ (htHeight l - shallow l i)) := by
    rw [bv_ofNat_sub hh (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : htHeight l - shallow l i < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, shl_ofNat, Nat.one_mul]
  have e2 : (BitVec.ofNat 64 H + (BitVec.ofNat 64 (2 ^ (htHeight l - shallow l i)) + BitVec.ofNat 64 (leafIdx l i)) <<< ((5#64 : Word).toNat % 64) : Word) =
      BitVec.ofNat 64 (H + 32 * leafSlot l i) := by
    rw [← BitVec.ofNat_add, show (5#64 : Word).toNat % 64 = 5 from rfl, shl_ofNat, ← BitVec.ofNat_add, Nat.mul_comm _ (2 ^ 5)]; rfl
  have e4 : (BitVec.ofNat 64 i + 1#64 : Word) = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add _ _).symm
  generalize leafSlot l i = q at *
  refine ⟨_, symRun_reloc b57 rfl (CodeAt_sub (code m) 57 13 (by decide)) s hpc ?_, ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.obligs, b57.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h.r21, h.r18, h10, h11, hm.m0, e1, e2]
    (
      repeat' with_reducible apply And.intro
      all_goals first
        | exact True.intro
        | (apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] <;> omega)
        | (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega))
  · simp only [SymState.toState_pc, b57.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, h.r21, hm.m8, e4, ult_ofNat (show i + 1 < 2 ^ 64 by omega) (show htN l < 2 ^ 64 by omega)]
    by_cases h0 : i + 1 < htN l <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> exact bv_reloc_off _ _ _ _ rfl
  · apply Pk.SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [b57.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h.r21, h.r18, h10, h11, hm.m0, e1, e2] <;> rintro rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at ha' <;> omega
  · exact (congrArg (· + 1#64) h.r22).trans e4
  all_goals
    simp only [SymState.toState_getMem, b57.res, memEval, Addr.eval, E.eval, BinOp.eval, h.r21, h.r18, h10, h11, hm.m0, e1, e2, BitVec.add_zero]
    (
      repeat first
        | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done))
        | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega))
      try rfl)


end
#print axioms trS_spec

end Alias29.Images.Tree
