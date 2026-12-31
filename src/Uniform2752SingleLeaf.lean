import Alias29TreeDoubleRun

/-! Statement and proofs; built by the lead before landing.

**The single-call leaf stub.** In `CODE_KG_dbl` / `CODE_SG_dbl` (Alias29Sections 37, 73) the words are

* word 0: `li x5, m` (`addi x5, x0, m`; in the 2,754 image `m = 15`),
* word 1: `srl x5, x5, x8`, word 2: `andi x5, x5, 1`,
* word 3: `bne x5, x0, +8`,
* word 4: `jal x0, hout_nodem` (keygen `0x1AE4`, sign `0x1ECC`), the fall-through of word 3, reached when bit `l` of `m` is clear.

`DoubleAt` (Alias29TreeDoubleRun 17) names words 0..3, 5..28, the call at 29 and 30..35 and no `CodeAt` covers word 4; `dbl_spec` (Alias29TreeDoubleRun 58) takes the other edge (bit set). This module states and proves the
other edge, for an arbitrary image and an arbitrary mask immediate.

* `SingleAt image T m`: `hout_nodem` code; word 0 as `∃ w, CodeAt image T.dbl [w] ∧ decodeInstruction w = some (.base (.ADDI .x5 .x0 m))` (the `li` immediate `m : BitVec 12` is a PARAMETER: `dblC0` is a fixed
  word list, so the word is stated by its decoding and the instance for a given mask is `⟨_, code, rfl⟩`); words 1..3 as `CodeAt image (T.dbl + 4) singleB` where `singleB := (dblC0.drop 1).take 3` (`srl`, `andi`, `bne`, which do not
  depend on `m`); the jump word 4 as `LeafJmpAt image (T.dbl + 0x10) T.hout_nodem` (Alias29TreeLeafBase 50).
* `single_spec`: from `s.pc = T.dbl`, `x8 = l`, the bit hypothesis `(signExtend12 m >>> (l % 64)) &&& 1 = 0` and the first answer `ans` at `ADDR_HOUT` (`HoutAt s ans`): after `18` steps and `21` cycles
  (`5` own instructions: `li`, `srl`, `andi`, `bne`, `jal`; `13` steps and `16` cycles of `hout_nodem`, `houtNodeM_spec`, Alias29TreeDouble 23), no hash call (0 extra blocks), the pc is `x1 &&& ~~~1` (return through `ra`),
  `x10`, `x11`, `x12` hold the 120-bit node `merkleNodeOf ans`, the registers outside `dblClob` and the whole memory are unchanged. `21 = 21 + 29 * dblN l` with `dblN l = 0`, the cost line of `dbl_spec`. -/
set_option autoImplicit false
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pk (hashBufRange writeHash_getMem_ne writeHash_getMem_words writeHash_regsPreserved)

def singleB : List (BitVec 32) := (dblC0.drop 1).take 3
abbrev sglBS.res : Result := eval% ((symRun {} singleB 0x1000#64 30).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem sglBS : (symRun {} singleB 0x1000#64 30) = some sglBS.res := Eq.refl (some sglBS.res)
#print axioms sglBS

structure SingleAt (image : Image) (E : TreeEnt) (m : BitVec 12) : Prop where
  hout_nodem : CodeAt image E.hout_nodem CODE_hout_nodem
  word0 : ∃ w, CodeAt image E.dbl [w] ∧ decodeInstruction w = some (.base (.ADDI .x5 .x0 m))
  mask : CodeAt image (E.dbl + 0x4#64) singleB
  jump : LeafJmpAt image (E.dbl + 0x10#64) E.hout_nodem

/-- `addi x5, x0, m`. -/
theorem steps_li {image : Image} {s : MachineState} {m : BitVec 12}
    (hf : fetch image s = some (.base (.ADDI .x5 .x0 m))) :
    ∃ u, Steps image s 1 1 u ∧ u.pc = s.pc + 4#64 ∧ u.getReg .x5 = signExtend12 m ∧
      (∀ r, r ≠ .x5 → u.getReg r = s.getReg r) ∧ (∀ a, u.getMem a = s.getMem a) := by
  have hs : ordinaryStep s (.base (.ADDI .x5 .x0 m)) =
      some ((s.setReg .x5 (s.getReg .x0 + signExtend12 m)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  refine ⟨_, Steps.step hf hs (Steps.refl _), ?_, ?_, ?_, ?_⟩
  · rfl
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      show s.getReg .x0 = 0#64 by rfl, BitVec.zero_add]
  · intro r hr
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  · intro a
    simp

/-- A `jal zero`. -/
theorem steps_jmp {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) =
      some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  exact Steps.step hf hs (Steps.refl _)

section
variable {image : Image} {T : TreeEnt} {m : BitVec 12} (hT : SingleAt image T m)
include hT

/-- **The single-call leaf stub**: the mask bit of the layer is clear, the stub jumps to `hout_nodem`. -/
theorem single_spec (s : MachineState) (hpc : s.pc = T.dbl) {l : Nat}
    (h8 : s.getReg .x8 = BitVec.ofNat 64 l)
    (hbit : (signExtend12 m >>> ((BitVec.ofNat 64 l).toNat % 64)) &&& 1#64 = 0#64)
    (ans : BitVec 256) (hA : HoutAt s ans) :
    ∃ t : MachineState, Steps image s 18 21 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧ t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      RegsPreserved dblClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨w0, c0, d0⟩ := hT.word0
  have hf0 : fetch image s = some (.base (.ADDI .x5 .x0 m)) := by
    rw [CodeAt.fetch_at c0 0 w0 rfl s (by rw [hpc]; simp), d0]
  obtain ⟨u, a0, pu, x5u, ru, mu⟩ := steps_li hf0
  have s1 := symRun_reloc sglBS rfl hT.mask u (by rw [pu, hpc])
    (by simp [Result.obligs, sglBS.res, Oblig.all])
  have u8 : u.getReg .x8 = BitVec.ofNat 64 l := (ru .x8 (by decide)).trans h8
  have c1 : sglBS.res.steps = 3 ∧ sglBS.res.cycles = 3 := ⟨rfl, rfl⟩
  rw [c1.1, c1.2] at s1
  have r1 : RegsPreserved dblClob u (sglBS.res.st.toState u (sglBS.res.pc.eval u + (T.dbl + 0x4#64 - 0x1000#64))) :=
    SymState.regsPreserved rfl u _
  have m1 : ∀ x, (sglBS.res.st.toState u (sglBS.res.pc.eval u + (T.dbl + 0x4#64 - 0x1000#64))).getMem x = u.getMem x :=
    SymState.memEq_of_nil rfl u _
  have p1 := bv_reloc_off T.dbl 0x4#64 (sglBS.res.pc.eval u) 0x10#64 (by
    simp only [sglBS.res, E.eval, BinOp.eval, CmpOp.eval, UnOp.eval, RegFile.get, x5u, u8, hbit]
    decide)
  generalize hv : sglBS.res.st.toState u (sglBS.res.pc.eval u + (T.dbl + 0x4#64 - 0x1000#64)) = v at *
  have v1' : v.getReg .x1 = u.getReg .x1 := by rw [← hv]; rfl
  have pv : v.pc = T.dbl + 0x10#64 := by rw [← hv, SymState.toState_pc, p1]
  obtain ⟨jw, off, jc, jd, jt⟩ := hT.jump
  have hf : fetch image v = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at jc 0 jw rfl v (by rw [pv]; simp), jd]
  have a2 := steps_jmp hf
  generalize hz : v.setPC (v.pc + signExtend21 off) = z at a2
  have pz : z.pc = T.hout_nodem := by rw [← hz]; change v.pc + signExtend21 off = _; rw [pv, jt]
  have rz : ∀ r, z.getReg r = v.getReg r := fun r => by rw [← hz, MachineState.getReg_setPC]
  have nz : ∀ x, z.getMem x = v.getMem x := fun x => by rw [← hz, MachineState.getMem_setPC]
  have v1 : z.getReg .x1 = s.getReg .x1 := by
    rw [rz, v1']
    exact ru .x1 (by decide)
  have e0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64 := by simpa using hA 0 (by decide)
  have e1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 := by simpa using hA 1 (by decide)
  have e2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 := by simpa using hA 2 (by decide)
  obtain ⟨t, a3, tp, t10, t11, t12, tr, tm⟩ := houtNodeM_spec hT.hout_nodem z pz ans
    ((nz _).trans ((m1 _).trans ((mu _).trans e0)))
    ((nz _).trans ((m1 _).trans ((mu _).trans e1)))
    ((nz _).trans ((m1 _).trans ((mu _).trans e2)))
  refine ⟨t, Steps.of_eq (a0.trans ((s1.trans a2).trans a3)) rfl rfl, ?_, t10, t11, t12, ?_, ?_⟩
  · rw [tp, v1]
  · intro r hr
    have hr' : r ∉ houtNodeC1Clob := fun h => hr (by
      simp only [houtNodeC1Clob, dblClob, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h | h | h | h <;> simp [h])
    have h5 : r ≠ .x5 := fun h => hr (by rw [h]; decide)
    rw [tr r hr', rz, r1 r hr, ru r h5]
  · intro a
    rw [tm, nz, m1, mu]
end

#print axioms steps_li
#print axioms single_spec
end Alias29.Images.FieldTree
