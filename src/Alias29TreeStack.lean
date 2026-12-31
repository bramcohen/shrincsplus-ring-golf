import Alias29TreeStep
/- Adapted from 2756 Match/Machine/TreeAll and S2795/Machine helpers. -/
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 6400
set_option linter.unusedSimpArgs false
def Saved (L : List (Reg × Nat)) (F : Nat) (s t : MachineState) : Prop := ∀ p ∈ L, t.getMem (BitVec.ofNat 64 (F + p.2)) = s.getReg p.1
def treeSave : List (Reg × Nat) :=
  [(.x1, 0), (.x8, 8), (.x9, 16), (.x18, 24), (.x19, 32), (.x20, 40), (.x21, 48), (.x22, 56), (.x23, 64), (.x24, 72), (.x25, 80)]
/-- Registers that `ht_tree` changes before it restores them. -/
def treeAll : List Reg := callerClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25]

theorem treeFrame (F : Nat) :
    (BitVec.ofNat 64 (F + 112) + 18446744073709551504#64 : Word) = BitVec.ofNat 64 (F + 0) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551512#64 : Word) = BitVec.ofNat 64 (F + 8) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551520#64 : Word) = BitVec.ofNat 64 (F + 16) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551528#64 : Word) = BitVec.ofNat 64 (F + 24) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551536#64 : Word) = BitVec.ofNat 64 (F + 32) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551544#64 : Word) = BitVec.ofNat 64 (F + 40) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551552#64 : Word) = BitVec.ofNat 64 (F + 48) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551560#64 : Word) = BitVec.ofNat 64 (F + 56) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551568#64 : Word) = BitVec.ofNat 64 (F + 64) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551576#64 : Word) = BitVec.ofNat 64 (F + 72) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551584#64 : Word) = BitVec.ofNat 64 (F + 80) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551600#64 : Word) = BitVec.ofNat 64 (F + 96) :=
  ⟨below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num)⟩

section
variable (m : Mode) {F l tree H M : Nat} {pr op : Word} {i : Nat}


theorem trP_spec (s : MachineState) (hpc : s.pc = m.base) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112))
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 112 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 H)
    (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) :
    ∃ t, Steps m.image s 20 20 t ∧ t.pc = m.base + 0x50#64 ∧ RegsPreserved treeAll s t ∧ MemEqOutside [(F, F + 104)] s t ∧
      TreeRegs t F l tree H M pr op 0 ∧ Saved treeSave F s t ∧ t.getMem (BitVec.ofNat 64 (F + 96)) = s.getReg .x16 := by
  unfold MEMORY_BYTES at hFhi
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := treeFrame F
  refine ⟨_, symRun_reloc b0 rfl (CodeAt_sub (code m) 0 20 (by decide)) s (by rw [hpc, BitVec.add_zero]) ?_,
    bv_reloc_off _ _ _ _ (by simp [b0.res, E.eval]), SymState.regsPreserved rfl s _, ?_, ⟨?_, ha0, ha1, ha2, ha3, ha4, ha5, rfl⟩, ?_, ?_⟩
  · simp only [Result.obligs, b0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]
    (
      repeat' with_reducible apply And.intro
      all_goals first
        | exact True.intro
        | (apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] <;> omega)
        | (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega))
  · apply Pk.SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [b0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11] <;>
      rintro rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at ha' <;> omega
  · simp only [SymState.toState_getReg, b0.res, RegFile.get, E.eval, BinOp.eval, hsp, f0, Nat.add_zero]
  · simp only [Saved, treeSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [SymState.toState_getMem, b0.res, memEval, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11] <;> (
        repeat first
          | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done))
          | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega))
        try rfl)
  · simp only [SymState.toState_getMem, b0.res, memEval, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]
    (
      repeat first
        | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done))
        | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega))
      try rfl)

/-- Exit. -/
theorem trX_spec (s : MachineState) (hpc : s.pc = m.base + 0x128#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hFhi : F + 112 ≤ MEMORY_BYTES) :
    ∃ t, Steps m.image s 13 13 t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x2 :: treeSave.map Prod.fst) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 112) ∧ ∀ p ∈ treeSave, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2)) := by
  unfold MEMORY_BYTES at hFhi
  have st1 := symRun_reloc b74 rfl (CodeAt_sub (code m) 74 12 (by decide)) s hpc (by
    simp only [Result.obligs, b74.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    (
      repeat' with_reducible apply And.intro
      all_goals first
        | exact True.intro
        | (apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] <;> omega)
        | (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)))
  have pc1 := bv_reloc_off m.base 0x128#64 (b74.res.pc.eval s) 0x158#64 (by simp [b74.res, E.eval])
  have st2 := Steps.of_ret (code m) 86 rfl (b74.res.st.toState s (b74.res.pc.eval s + (m.base + 0x128#64 - 0x1000#64)))
    (by rw [SymState.toState_pc,pc1])
  refine ⟨_, st1.trans st2, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := .x2 :: treeSave.map Prod.fst) rfl s _ r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, b74.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add]
  · simp only [treeSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC,
      SymState.toState_getReg, b74.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]

/-- Arguments of the search. -/
theorem trT_spec (s : MachineState) (hpc : s.pc = m.base + 0x118#64) (h : TreeRegs s F l tree H M pr op i) (hF8 : F % 8 = 0) (hFhi : F + 112 ≤ MEMORY_BYTES) :
    ∃ t, Steps m.image s 3 3 t ∧ t.pc = m.base + 0x124#64 ∧ RegsPreserved [.x10, .x11, .x12] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = s.getMem (BitVec.ofNat 64 (F + 96)) ∧ t.getReg .x11 = BitVec.ofNat 64 H ∧ t.getReg .x12 = BitVec.ofNat 64 tree := by
  unfold MEMORY_BYTES at hFhi
  refine ⟨_, symRun_reloc b70 rfl (CodeAt_sub (code m) 70 3 (by decide)) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [b70.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩
  · simp only [Result.obligs, b70.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r2]
    (
      repeat' with_reducible apply And.intro
      all_goals first
        | exact True.intro
        | (apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] <;> omega)
        | (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega))
  · simp only [SymState.toState_getReg, b70.res, RegFile.get, E.eval, BinOp.eval, h.r2, BitVec.ofNat_add]
  · exact h.r18
  · exact h.r9


end
#print axioms trP_spec

end Alias29.Images.Tree
