import Alias29TreeStep

/-! Statement and proofs; built by the lead before landing.

The two `ht_tree` branches with no block in `Alias29TreeBlocks` / `Alias29TreeStep`, for either image through `Mode`. The decode of `CODE_ht_tree` (the same words in both images; word `j` at `m.base + 4 * j`):

```
33 bne x22, x19, +28      -- to word 40 when i ≠ pr          (trD_spec: 0x84, to 0xa0 or 0x88)
34 lui x5, 0x1            \
35 addi x5, x5, 864        |  x5 := 0x1360
36 ld x10, 0(x5)           |  x10, x11, x12 := the words at 0x1360, 0x1368, 0x1370
37 ld x11, 8(x5)           |
38 ld x12, 16(x5)          |
39 jal x0, +48            /  to word 51 (0xcc, the start of trR_spec)
40 addi x13, x0, 0        \
41 bne x22, x20, +8       /  to word 43 when i ≠ op          (trF_spec: 0xa0, to 0xa8 or 0xac)
42 ld x13, 112(x21)          x13 := metadata word 14 (the word at M + 112), then falls through to word 43 (0xac, trH_spec)
```
(`x22` is the leaf counter `i`, `x19 = pr`, `x20 = op`, `x21 = M` the metadata row.) The branch taken when the leaf counter equals `pr` loads three words from `0x1360` and jumps over words 40 to 50; the branch at word 41 loads metadata word 14.

* `trE_spec` (words 34 to 39, six steps): from `pc = m.base + 0x88` to `pc = m.base + 0xcc`; registers outside `[x5, x10, x11, x12]` and all memory unchanged; `x5 = 0x1360`, and `x10`, `x11`, `x12` are the words at `0x1360`, `0x1368`, `0x1370` of the start state.
* `trG_spec` (word 42, one step): from `pc = m.base + 0xa8` to `pc = m.base + 0xac`; only `x13` changes, to the word at `M + 112` of the start state, which is `slotA (1 + htChainOff l)` under `MetaR`.

**Does the block command cut a branch?** No: the command `shrincs_block` runs a segment of straight code, and `symRun` evaluates a closing `jal x0` (its relocation lemma `execInstrBr_reloc` covers `JAL .x0`), so `b34 := segment 34 6` contains the jump and `r.pc.eval` is `4096 + 20 + 48 = 4164`, which is word 51. The branches themselves (words 33 and 41) are the one-word and two-word blocks `b33` and `b40` of `trD_spec` and `trF_spec`; the segments here start at the branch targets, so no segment boundary cuts a branch.

**Joint satisfiability.** `trE_spec` has the premises `pc = m.base + 0x88` (reached from `trD_spec` when `i = pr`); the addresses `0x1360 .. 0x1378` are 8-aligned and below the memory size, so the three loads are valid at every state. `trG_spec` has `pc = m.base + 0xa8` (reached from `trF_spec` when `i = op`) and the metadata premises `M % 8 = 0`, `M + 128 ≤ MEMORY_BYTES` of `trH_spec`. -/
set_option autoImplicit false
set_option maxRecDepth 6400
set_option linter.unusedSimpArgs false
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp

abbrev b34.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 0x1360#64), r10 := (.ld (.c 0x1360#64)), r11 := (.ld (.c 0x1368#64)), r12 := (.ld (.c 0x1370#64)) }, [], []⟩, (.c 0x1044#64), .jump, 6, 6⟩
theorem b34 : (symRun {noAlias:=true} (segment 34 6) 4096#64 24) = some b34.res := by rfl
abbrev b42.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r13 := (.ld (.bin .add (.reg .x21) (.c 112#64))) }, [], [.valid ⟨(some (.reg .x21)), 112#64⟩ 8]⟩, (.c 0x1004#64), .endOfCode, 1, 1⟩
theorem b42 : (symRun {noAlias:=true} (segment 42 1) 4096#64 24) = some b42.res := by rfl

section
variable (m : Mode) {F l tree H M : Nat} {pr op : Word} {i : Nat}

/-- Words 34 to 39: the three words at `0x1360`, then the jump to word 51. -/
theorem trE_spec (s : MachineState) (hpc : s.pc = m.base + 0x88#64) :
    ∃ t, Steps m.image s 6 6 t ∧ t.pc = m.base + 0xcc#64 ∧ RegsPreserved [.x5, .x10, .x11, .x12] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x5 = 0x1360#64 ∧ t.getReg .x10 = s.getMem 0x1360#64 ∧
      t.getReg .x11 = s.getMem 0x1368#64 ∧ t.getReg .x12 = s.getMem 0x1370#64 := by
  refine ⟨_, symRun_reloc b34 rfl (CodeAt_sub (code m) 34 6 (by decide)) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [b34.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_, ?_⟩
  · simp only [Result.obligs, b34.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    first | ((repeat' with_reducible apply And.intro); all_goals first | exact True.intro | (apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] <;> omega) | (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)) | decide
  all_goals
    simp only [SymState.toState_getReg, b34.res, RegFile.get, RegFile.init, E.eval, BinOp.eval]
    try (first | rfl | decide)

/-- Word 42: metadata word 14 into `x13`. -/
theorem trG_spec (s : MachineState) (hpc : s.pc = m.base + 0xa8#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, Steps m.image s 1 1 t ∧ t.pc = m.base + 0xac#64 ∧ RegsPreserved [.x13] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x13 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_reloc b42 rfl (CodeAt_sub (code m) 42 1 (by decide)) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [b42.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_⟩
  · simp only [Result.obligs, b42.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r21]
    ((repeat' with_reducible apply And.intro); all_goals first | exact True.intro | (apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] <;> omega) | (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega))
  · simp only [SymState.toState_getReg, b42.res, RegFile.get, RegFile.init, E.eval, BinOp.eval, h.r21, hm.m112]

end
#print axioms trE_spec
#print axioms trG_spec

end Alias29.Images.Tree
