import Alias29TreeDouble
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
def dblMask := 15
def dblC0 := unpack 32 4 Sections.CODE_KG_dbl
def dblC1 := (unpack 32 36 Sections.CODE_KG_dbl).drop 5 |>.take 24
def dblC2 := (unpack 32 36 Sections.CODE_KG_dbl).drop 30
structure DoubleAt (image : Image) (E : TreeEnt) : Prop where
  hout_nodem : CodeAt image E.hout_nodem CODE_hout_nodem
  dbl_s0 : CodeAt image (E.dbl + 0x0#64) dblC0
  dbl_s1 : CodeAt image (E.dbl + 0x14#64) dblC1
  dbl_c1 : CallAt image (E.dbl + 0x74#64) E.hout_nodem
  dbl_s2 : CodeAt image (E.dbl + 0x78#64) dblC2
theorem mask_bit {l : Nat} (hl : l < 4) :
    (BitVec.ofNat 64 dblMask >>> ((BitVec.ofNat 64 l).toNat % 64)) &&& 1#64 = BitVec.ofNat 64 (dblN l) := by
  interval_cases l <;> decide
theorem dblN_le (l : Nat) : dblN l ≤ 1 := by unfold dblN; cases DBL l <;> decide

/-- Registers the stub may change. -/
def dblClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28]

theorem decode_jr_t3 : decodeInstruction 0x000e0067#32 = some (.base (.JALR .x0 .x28 0#12)) := rfl

/-- `jalr zero, 0(t3)`. -/
theorem steps_jr_t3 {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x000e0067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC (s.getReg .x28 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x28 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc, decode_jr_t3]
  have hs : ordinaryStep s (.base (.JALR .x0 .x28 0#12)) = some (s.setPC (s.getReg .x28 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

def dbA : List (BitVec 32) := (dblC0.drop 0).take 4
def dbB : List (BitVec 32) := (dblC1.drop 0).take 22
def dbC : List (BitVec 32) := (dblC1.drop 23).take 1
def dbD : List (BitVec 32) := (dblC2.drop 0).take 5
abbrev dbAS.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.c 15#64) (.reg .x8))
  let e1 : E := (.bin .and e0 (.c 1#64))
  ⟨⟨{ RegFile.init with r5 := e1 }, [], []⟩, (.ite .ne e1 (.c 0#64) (.c 0x1014#64) (.c 0x1010#64)), .branch, 4, 4⟩
theorem dbAS : (symRun {} dbA 0x1000#64 30) = some dbAS.res := by rfl
abbrev dbBS.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.c 0x1058#64))
  let e1 : E := (.bin .sll (.reg .x18) (.c 16#64))
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r6 := e0, r7 := e1, r11 := (.c 64#64), r12 := (.c 0x1040#64) }, [(⟨(some (.reg .x10)), 56#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 48#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 40#64⟩, e0), (⟨(some (.reg .x10)), 32#64⟩, (.ld (.c 0x1050#64))), (⟨(some (.reg .x10)), 24#64⟩, (.ld (.c 0x1048#64))), (⟨(some (.reg .x10)), 16#64⟩, (.ld (.c 0x1040#64))), (⟨(some (.reg .x10)), 8#64⟩, (.reg .x9)), (⟨(some (.reg .x10)), 0#64⟩, (.bin .or (.bin .sll (.bin .or (.bin .sll (.reg .x8) (.c 4#64)) (.c 9#64)) (.c 8#64)) e1))], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .ne ⟨none, 0x1058#64⟩ ⟨(some (.reg .x10)), 0#64⟩, .ne ⟨none, 0x1058#64⟩ ⟨(some (.reg .x10)), 8#64⟩, .ne ⟨none, 0x1058#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .ne ⟨none, 0x1058#64⟩ ⟨(some (.reg .x10)), 24#64⟩, .ne ⟨none, 0x1058#64⟩ ⟨(some (.reg .x10)), 32#64⟩, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .ne ⟨none, 0x1050#64⟩ ⟨(some (.reg .x10)), 0#64⟩, .ne ⟨none, 0x1050#64⟩ ⟨(some (.reg .x10)), 8#64⟩, .ne ⟨none, 0x1050#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .ne ⟨none, 0x1050#64⟩ ⟨(some (.reg .x10)), 24#64⟩, .valid ⟨(some (.reg .x10)), 24#64⟩ 8, .ne ⟨none, 0x1048#64⟩ ⟨(some (.reg .x10)), 0#64⟩, .ne ⟨none, 0x1048#64⟩ ⟨(some (.reg .x10)), 8#64⟩, .ne ⟨none, 0x1048#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .valid ⟨(some (.reg .x10)), 16#64⟩ 8, .ne ⟨none, 0x1040#64⟩ ⟨(some (.reg .x10)), 0#64⟩, .ne ⟨none, 0x1040#64⟩ ⟨(some (.reg .x10)), 8#64⟩, .valid ⟨(some (.reg .x10)), 8#64⟩ 8, .valid ⟨(some (.reg .x10)), 0#64⟩ 8]⟩, (.c 0x1058#64), .endOfCode, 22, 22⟩
theorem dbBS : (symRun { noAlias := true } dbB 0x1000#64 60) = some dbBS.res := by rfl
abbrev dbCS.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r28 := (.reg .x1) }, [], []⟩, (.c 0x1004#64), .endOfCode, 1, 1⟩
theorem dbCS : (symRun {} dbC 0x1000#64 30) = some dbCS.res := by rfl
abbrev dbDS.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.reg .x11) (.c 56#64))
  let e1 : E := (.bin .sll e0 (.c 55#64))
  ⟨⟨{ RegFile.init with r6 := e1, r11 := (.bin .or (.bin .srl (.bin .sll (.reg .x11) (.c 9#64)) (.c 9#64)) e1) }, [], []⟩, (.c 0x1014#64), .endOfCode, 5, 5⟩
theorem dbDS : (symRun {} dbD 0x1000#64 30) = some dbDS.res := by rfl

section
variable {image : Image} {T : TreeEnt} (hT : DoubleAt image T)
include hT

/-- **The leaf stub**, entered by `jal ra` with the first answer at `ADDR_HOUT` and the leaf block (64 bytes) at `a0`. -/
theorem dbl_spec (s : MachineState) (hpc : s.pc = T.dbl) {l tree lf A : Nat} {a : BitVec 256} (hl : l < 4) (hlf : lf < 4096)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 l) (h9 : s.getReg .x9 = BitVec.ofNat 64 tree) (h18 : s.getReg .x18 = BitVec.ofNat 64 lf)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 A) (hA1 : 0x1600 ≤ A) (hA2 : A + 64 ≤ 0x1780) (hA3 : A % 8 = 0) (hA : HoutAt s a) :
    SimRun image s (leafFinM l tree lf a) 48 (fun t nd c => t.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ InLeaf l nd ∧
      RegsPreserved dblClob s t ∧ MemEqOutside [(0x1000, 0x1060), (A, A + 64)] s t ∧ Cost c (21 + 29 * dblN l) (dblN l)) := by
  have hid : ∀ r ∈ dblClob, r ∈ dblClob := fun _ h => h
  have s1 := symRun_reloc dbAS rfl (piece (off' := 0x0#64) hT.dbl_s0 0 4 (by decide) rfl) s (by rw [hpc]; exact (BitVec.add_zero _).symm)
    (by simp [Result.obligs, dbAS.res, Oblig.all])
  have v5 : (dbAS.res.st.toState s (dbAS.res.pc.eval s + (T.dbl + 0x0#64 - 0x1000#64))).getReg .x5 = BitVec.ofNat 64 (dblN l) := by
    simp only [SymState.toState_getReg, dbAS.res, RegFile.get, E.eval, BinOp.eval, h8]
    exact mask_bit hl
  have r1 : RegsPreserved dblClob s (dbAS.res.st.toState s (dbAS.res.pc.eval s + (T.dbl + 0x0#64 - 0x1000#64))) := SymState.regsPreserved rfl s _
  have m1 : ∀ x, (dbAS.res.st.toState s (dbAS.res.pc.eval s + (T.dbl + 0x0#64 - 0x1000#64))).getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have c1 : dbAS.res.steps = 4 ∧ dbAS.res.cycles = 4 := ⟨rfl, rfl⟩
  rw [c1.1, c1.2] at s1
  have hd : DBL l = true := rfl
  · -- a doubled leaf: the second call
    have h0 : dblN l = 1 := by simp [dblN, hd]
    have e := v5
    rw [h0] at e
    simp only [SymState.toState_getReg, dbAS.res, RegFile.get, E.eval, BinOp.eval, h8] at e
    have p1 := bv_reloc_off T.dbl 0x0#64 (dbAS.res.pc.eval s) 0x14#64 (by
      simp only [dbAS.res, E.eval, BinOp.eval, CmpOp.eval, UnOp.eval, h8, e]; decide)
    have q10 : (dbAS.res.st.toState s (dbAS.res.pc.eval s + (T.dbl + 0x0#64 - 0x1000#64))).getReg .x10 = BitVec.ofNat 64 A :=
      (show _ = s.getReg .x10 from rfl).trans h10
    generalize hu : dbAS.res.st.toState s (dbAS.res.pc.eval s + (T.dbl + 0x0#64 - 0x1000#64)) = u at *
    have pu : u.pc = T.dbl + 0x14#64 := by rw [← hu, SymState.toState_pc, p1]
    have u8 := (r1 .x8 (by decide)).trans h8
    have u9 := (r1 .x9 (by decide)).trans h9
    have u18 := (r1 .x18 (by decide)).trans h18
    have u1 : u.getReg .x1 = s.getReg .x1 := by rw [← hu]; rfl
    have hAu : ∀ i < 4, u.getMem (ADDR_HOUT + BitVec.ofNat 64 (8 * i)) = a.extractLsb' (64 * i) 64 := fun i hi => (m1 _).trans (hA i hi)
    have hAneW : ∀ x y : Word, (BitVec.ofNat 64 A + x = BitVec.ofNat 64 A + y) = (x = y) := fun x y =>
      propext ⟨fun h => by
        apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)] at this
        have := x.isLt
        have := y.isLt
        omega, fun h => by rw [h]⟩
    have hAc : ∀ i c, i < 64 → c < 0x1100 → (BitVec.ofNat 64 c = BitVec.ofNat 64 A + BitVec.ofNat 64 i) = False := fun i c hi hc =>
      propext ⟨fun h => by
        rw [bv_ofNat_add] at h
        have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
        omega, False.elim⟩
    have w0 : u.getMem 4160#64 = a.extractLsb' 0 64 := by rw [show (4160#64 : Word) = ADDR_HOUT + BitVec.ofNat 64 (8 * 0) from by decide]; exact hAu 0 (by decide)
    have w1 : u.getMem 4168#64 = a.extractLsb' 64 64 := by rw [show (4168#64 : Word) = ADDR_HOUT + BitVec.ofNat 64 (8 * 1) from by decide]; exact hAu 1 (by decide)
    have w2 : u.getMem 4176#64 = a.extractLsb' 128 64 := by rw [show (4176#64 : Word) = ADDR_HOUT + BitVec.ofNat 64 (8 * 2) from by decide]; exact hAu 2 (by decide)
    have w3 : u.getMem 4184#64 = a.extractLsb' 192 64 := by rw [show (4184#64 : Word) = ADDR_HOUT + BitVec.ofNat 64 (8 * 3) from by decide]; exact hAu 3 (by decide)
    have s3 := symRun_reloc dbBS rfl (piece (off' := 0x14#64) hT.dbl_s1 0 22 (by decide) rfl) u pu (by
      simp only [Result.obligs, dbBS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, q10, and_true]
      simp only [bv_ofNat_add]
      repeat' apply And.intro
      all_goals first | exact ofNat_valid (by omega) (by omega) | exact ofNat_ne (by omega) (by omega) (by omega))
    have c3 : dbBS.res.steps = 22 ∧ dbBS.res.cycles = 22 := ⟨rfl, rfl⟩
    rw [c3.1, c3.2] at s3
    have p3 := bv_reloc_off T.dbl 0x14#64 (dbBS.res.pc.eval u) 0x6c#64 (by simp [dbBS.res, E.eval])
    generalize hv : dbBS.res.st.toState u (dbBS.res.pc.eval u + (T.dbl + 0x14#64 - 0x1000#64)) = v at *
    have v5 : v.getReg .x5 = 0#64 := by rw [← hv]; rfl
    have v10 : v.getReg .x10 = BitVec.ofNat 64 A := by rw [← hv]; exact (show _ = u.getReg .x10 from rfl).trans q10
    have v11 : v.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by rw [← hv]; rfl
    have v12 : v.getReg .x12 = ADDR_HOUT := by rw [← hv]; rfl
    have v1 : v.getReg .x1 = s.getReg .x1 := by rw [← hv]; exact (show _ = u.getReg .x1 from rfl).trans u1
    have r3 : RegsPreserved dblClob u v := by rw [← hv]; exact SymState.regsPreserved rfl u _
    have m3 : MemEqOutside [(A, A + 64)] u v := fun x hx => by
      have h := hx (A, A + 64) (by simp)
      rw [← hv]
      apply Pk.memEval_eq_of_ne
      simp only [dbBS.res, List.forall_mem_cons, Addr.eval, E.eval, BinOp.eval, q10, List.forall_mem_nil, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> (rintro rfl; rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at h; simp only at h; omega)
    have hq : hashInput v = wireLeaf2 l tree lf a := by
      unfold wireLeaf2 wireRep
      apply hashInput_eq_mkQuery _ (BitVec.ofNat 64 A) 1 (by decide) _ v10 v11 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      intro j hj
      rw [← hv]
      interval_cases j <;> simp only [SymState.toState_getMem, dbBS.res, memEval, Addr.eval, E.eval, BinOp.eval, u8, u9, q10, u18, w0, w1, w2, w3,
        Nat.reduceMul, hAc] <;> simp (config := { decide := true }) only [hAneW, ↓reduceIte]
      exact hdr_rep l lf (by omega) (by omega)
    have pv : v.pc = (T.dbl + 0x14#64) + BitVec.ofNat 64 (4 * 22) := by rw [← hv, SymState.toState_pc, p3, BitVec.add_assoc]; rfl
    have hf : fetch image v = some (.base .ECALL) := by
      rw [CodeAt.fetch_at hT.dbl_s1 22 0x00000073#32 rfl v pv, decode_ecall]
    have hav := hashArgumentsValid_of v (BitVec.ofNat 64 A) ADDR_HOUT 1 v10 v11 v12 le_rfl (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hA3)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by decide) (by decide)
    rw [show leafFinM l tree lf a = hQuery (wireLeaf2 l tree lf a) >>= fun a2 => pure (leafNodeOf l a2) by simp [leafFinM, hd]]
    refine (Pk.simPre (s1.trans s3) (SimRun.bind_flat (SimRun.of_hash hf v5 hav hq) (m₂ := 21)
      (Q := fun t nd c => t.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ InLeaf l nd ∧ RegsPreserved dblClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (A, A + 64)] s t ∧ Cost c 24 1) (fun w a2 c hw _ => ?_)) ?_).conseq (by decide) (fun _ _ _ h _ => h)
    · obtain ⟨rfl, rfl⟩ := hw
      have hwo := writeHash_getMem_words v a2
      rw [v12] at hwo
      have s4 := symRun_reloc dbCS rfl (piece (off' := 0x70#64) hT.dbl_s1 23 1 (by decide) rfl) (writeHash v a2) (by rw [writeHash_pc, pv, BitVec.add_assoc, BitVec.add_assoc]; rfl)
        (by simp [Result.obligs, dbCS.res, Oblig.all])
      have p4 := bv_reloc_off T.dbl 0x70#64 (dbCS.res.pc.eval (writeHash v a2)) 0x74#64 (by simp [dbCS.res, E.eval])
      generalize hw4 : dbCS.res.st.toState (writeHash v a2) (dbCS.res.pc.eval (writeHash v a2) + (T.dbl + 0x70#64 - 0x1000#64)) = w4 at *
      have t28 : w4.getReg .x28 = s.getReg .x1 := by
        rw [← hw4]; exact (show _ = (writeHash v a2).getReg .x1 from rfl).trans ((writeHash_getReg _ _ _).trans v1)
      have r4 : RegsPreserved dblClob (writeHash v a2) w4 := by rw [← hw4]; exact SymState.regsPreserved rfl _ _
      have m4 : ∀ x, w4.getMem x = (writeHash v a2).getMem x := by rw [← hw4]; exact SymState.memEq_of_nil rfl _ _
      have c4 : dbCS.res.steps = 1 ∧ dbCS.res.cycles = 1 := ⟨rfl, rfl⟩
      rw [c4.1, c4.2] at s4
      obtain ⟨w5, s5, p5, ra5, r5, m5⟩ := call_step hT.dbl_c1 w4 (by rw [← hw4, SymState.toState_pc, p4])
      obtain ⟨y, s6, yp, y10, y11, y12, yr, ym⟩ := houtNodeM_spec hT.hout_nodem w5 p5 a2 ((m5 _).trans ((m4 _).trans (by simpa using hwo.1)))
        ((m5 _).trans ((m4 _).trans hwo.2.1)) ((m5 _).trans ((m4 _).trans hwo.2.2.1))
      rw [ra5] at yp
      have y28 : y.getReg .x28 = s.getReg .x1 := (yr .x28 (by decide)).trans ((r5 .x28 (by decide)).trans t28)
      have s7 := symRun_reloc dbDS rfl (piece (off' := 0x78#64) hT.dbl_s2 0 5 (by decide) rfl) y (by rw [yp, BitVec.add_assoc]; rfl)
        (by simp [Result.obligs, dbDS.res, Oblig.all])
      have p7 := bv_reloc_off T.dbl 0x78#64 (dbDS.res.pc.eval y) 0x8c#64 (by simp [dbDS.res, E.eval])
      generalize hw7 : dbDS.res.st.toState y (dbDS.res.pc.eval y + (T.dbl + 0x78#64 - 0x1000#64)) = w7 at *
      have c7 : dbDS.res.steps = 5 ∧ dbDS.res.cycles = 5 := ⟨rfl, rfl⟩
      rw [c7.1, c7.2] at s7
      have s8 := steps_jr_t3 hT.dbl_s2 5 rfl w7 (by rw [← hw7, SymState.toState_pc, p7, BitVec.add_assoc]; rfl)
      have z28 : w7.getReg .x28 = s.getReg .x1 := by rw [← hw7]; exact (show _ = y.getReg .x28 from rfl).trans y28
      obtain ⟨k0, k1, k2⟩ := leaf_words hd a2
      have n10 : w7.getReg .x10 = nodeLo0 (leafNodeOf l a2) := by rw [← hw7]; exact ((show _ = y.getReg .x10 from rfl).trans y10).trans k0.symm
      have n11 : w7.getReg .x11 = nodeLo1 (leafNodeOf l a2) := by rw [← hw7, k1, ← y11]; rfl
      have n12 : w7.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (leafNodeOf l a2)) := by rw [← hw7, k2, ← y12]; rfl
      have r7 : RegsPreserved dblClob y w7 := by rw [← hw7]; exact SymState.regsPreserved rfl _ _
      have m7 : ∀ x, w7.getMem x = y.getMem x := by rw [← hw7]; exact SymState.memEq_of_nil rfl _ _
      refine Pk.simPure _ (((s4.trans s5).trans s6).trans (s7.trans s8)) ⟨?_, ⟨?_, ?_, ?_⟩, inLeaf_leafNodeOf l a2, ?_, ?_, ?_⟩
      · show w7.getReg .x28 &&& ~~~1#64 = _
        rw [z28]
      · rw [MachineState.getReg_setPC]; exact n10
      · rw [MachineState.getReg_setPC]; exact n11
      · rw [MachineState.getReg_setPC]; exact n12
      · intro r hr
        rw [MachineState.getReg_setPC]
        exact ((((r1.trans r3 hid hid).trans (fun r _ => writeHash_getReg _ _ _) hid hid).trans r4 hid hid).trans
          (r5.mono (by decide) : RegsPreserved dblClob w4 w5) hid hid |>.trans yr hid (by decide) |>.trans r7 hid hid) r hr
      · intro x hx
        rw [MachineState.getMem_setPC, m7, ym, m5, m4]
        have h0 := hx (0x1000, 0x1060) (by simp)
        rw [writeHash_getMem_ne _ _ _ (by rw [v12]; rintro rfl; revert h0; decide) (by rw [v12]; rintro rfl; revert h0; decide)
          (by rw [v12]; rintro rfl; revert h0; decide) (by rw [v12]; rintro rfl; revert h0; decide)]
        rw [m3 x (fun r hr => hx r (by simp at hr; simp [hr])), m1]
      · have hb : (wireLeaf2 l tree lf a).blocks = 1 := rfl
        refine ⟨?_, ?_, rfl⟩ <;> simp only [ExecCost.add, hb] <;> omega
    · rintro t nd c ⟨q1', q2', q3', q4', q5', q6'⟩
      exact ⟨q1', q2', q3', q4', q5', cost_mono (cost_add (cost_steps _ _) q6') (by simp [h0]) (by simp [h0])⟩

end

#print axioms dbl_spec

end Alias29.Images.FieldTree
