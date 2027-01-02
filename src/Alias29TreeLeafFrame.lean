import Alias29TreeLeafStep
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
def CODE_zeroLoop : List (BitVec 32) := [0x0002b023#32, 0x00828293#32, 0xfe62ece3#32]
abbrev zeroLoopSym.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x5) (.c 8#64))
  ⟨⟨{ RegFile.init with r5 := e0 }, [(⟨(some (.reg .x5)), 0#64⟩, (.c 0#64))], [.valid ⟨(some (.reg .x5)), 0#64⟩ 8]⟩, (.ite .ltu e0 (.reg .x6) (.c 0x1000#64) (.c 0x100c#64)), .branch, 3, 3⟩
theorem zeroLoopSym : (symRun {} CODE_zeroLoop 0x1000#64 6) = some zeroLoopSym.res := by rfl
private theorem zeroLoopIndep : allPcIndep CODE_zeroLoop = true := rfl
private theorem zeroLoopPres : regFilePreserved [.x5] zeroLoopSym.res.st.regs = true := rfl

theorem zeroLoop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_zeroLoop)
    (lo hi : Nat) (hlo8 : lo % 8 = 0) (hhi8 : hi % 8 = 0) (hle : lo < hi) (hhiM : hi ≤ 0x1000000) :
    ∀ (cnt : Nat) (cur : Nat) (_hcur8 : cur % 8 = 0) (_hlo_cur : lo ≤ cur)
      (_hcnt : cur + 8 * (cnt + 1) = hi) (s : MachineState),
      s.pc = base →
      s.getReg .x5 = BitVec.ofNat 64 cur →
      s.getReg .x6 = BitVec.ofNat 64 hi →
      ∃ t : MachineState,
        Steps image s (3 * (cnt + 1)) (3 * (cnt + 1)) t ∧
        t.pc = base + 12#64 ∧
        RegsPreserved [.x5] s t ∧
        (∀ j, cur ≤ j → j < hi → j % 8 = 0 → t.getMem (BitVec.ofNat 64 j) = 0#64) ∧
        MemEqOutside [(cur, hi)] s t := by
  intro cnt
  induction cnt with
  | zero =>
    intro cur hcur8 hlo_cur hcnt s hpc hx5 hx6
    have hobl : zeroLoopSym.res.obligs s := by
      simp only [Result.obligs, zeroLoopSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx5,
        BitVec.add_zero, and_true]
      exact accessValid_of_nat (BitVec.ofNat 64 cur) 8
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hcur8)
    have hst := symRun_reloc zeroLoopSym zeroLoopIndep hcode s hpc hobl
    set u := zeroLoopSym.res.st.toState s (zeroLoopSym.res.pc.eval s + (base - 0x1000#64)) with hu
    have hadd8 : BitVec.ofNat 64 cur + 8#64 = BitVec.ofNat 64 hi := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hultF : (BitVec.ofNat 64 hi).ult (BitVec.ofNat 64 hi) = false := by simp [BitVec.ult]
    refine ⟨u, Steps.of_eq hst (by simp [zeroLoopSym.res]) (by simp [zeroLoopSym.res]), ?_,
      SymState.regsPreserved zeroLoopPres s _, ?_, ?_⟩
    · simp only [hu, SymState.toState_pc, zeroLoopSym.res, E.eval, BinOp.eval, CmpOp.eval,
        hx5, hx6, hadd8, hultF, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    · intro j hj1 hj2 hj8
      have hjc : j = cur := by omega
      subst hjc
      simp [hu, SymState.toState_getMem, zeroLoopSym.res, memEval, Addr.eval, E.eval, hx5]
    · apply Pk.SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (cur, hi) (by simp)
      simp only [zeroLoopSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hx5, BitVec.add_zero, bv_ofNat_toNat_of_lt (by omega : cur < 2 ^ 64)] at this
      omega
  | succ k ih =>
    intro cur hcur8 hlo_cur hcnt s hpc hx5 hx6
    have hobl : zeroLoopSym.res.obligs s := by
      simp only [Result.obligs, zeroLoopSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx5,
        BitVec.add_zero, and_true]
      exact accessValid_of_nat (BitVec.ofNat 64 cur) 8
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hcur8)
    have hst := symRun_reloc zeroLoopSym zeroLoopIndep hcode s hpc hobl
    set u := zeroLoopSym.res.st.toState s (zeroLoopSym.res.pc.eval s + (base - 0x1000#64)) with hu
    have hadd8 : BitVec.ofNat 64 cur + 8#64 = BitVec.ofNat 64 (cur + 8) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    have hultT : (BitVec.ofNat 64 (cur + 8)).ult (BitVec.ofNat 64 hi) = true := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : cur + 8 < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : hi < 2 ^ 64), decide_eq_true (by omega)]
    have hupc : u.pc = base := by
      simp only [hu, SymState.toState_pc, zeroLoopSym.res, E.eval, BinOp.eval, CmpOp.eval,
        hx5, hx6, hadd8, hultT, ↓reduceIte]
      have h := bv_reloc_eq base 0x1000#64 0#64 rfl
      simp only [BitVec.add_zero] at h
      exact h
    have hreg1 : RegsPreserved [.x5] s u := SymState.regsPreserved zeroLoopPres s _
    have hmem1 : MemEqOutside [(cur, hi)] s u := by
      apply Pk.SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (cur, hi) (by simp)
      simp only [zeroLoopSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hx5, BitVec.add_zero, bv_ofNat_toNat_of_lt (by omega : cur < 2 ^ 64)] at this
      omega
    obtain ⟨t, hstT, htpc, hregT, hzeroT, hmemT⟩ := ih (cur + 8) (by omega) (by omega) (by omega) u hupc
      (by simp [hu, zeroLoopSym.res, RegFile.get, E.eval, BinOp.eval, hx5, hadd8])
      (by rw [hreg1 .x6 (by decide), hx6])
    refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [zeroLoopSym.res]; omega) (by simp [zeroLoopSym.res]; omega),
      htpc, hreg1.trans hregT (fun _ h => h) (fun _ h => h), ?_, ?_⟩
    · intro j hj1 hj2 hj8
      by_cases hjc : j = cur
      · subst hjc
        rw [hmemT (BitVec.ofNat 64 j) (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        simp [hu, SymState.toState_getMem, zeroLoopSym.res, memEval, Addr.eval, E.eval, hx5]
      · exact hzeroT j (by omega) hj2 hj8
    · intro a ha
      have h0 := ha (cur, hi) (by simp)
      rw [hmemT a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; omega)]
      exact hmem1 a ha
def lfZ := (CODE_ht_leaf.drop 25).take 1
abbrev lfZSym.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r27 := (.c 0#64) }, [], []⟩, (.c 0x1004#64), .endOfCode, 1, 1⟩
theorem lfZSym : (symRun {} lfZ 0x1000#64 30) = some lfZSym.res := by rfl
def lfX : List (BitVec 32) := (CODE_ht_leaf_s5.drop 0).take 11
abbrev lfXSym.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.ld (.reg .x2)), r2 := (.bin .add (.reg .x2) (.c 128#64)), r8 := (.ld (.bin .add (.reg .x2) (.c 8#64))), r9 := (.ld (.bin .add (.reg .x2) (.c 16#64))), r18 := (.ld (.bin .add (.reg .x2) (.c 24#64))), r19 := (.ld (.bin .add (.reg .x2) (.c 32#64))), r20 := (.ld (.bin .add (.reg .x2) (.c 40#64))), r21 := (.ld (.bin .add (.reg .x2) (.c 48#64))), r22 := (.ld (.bin .add (.reg .x2) (.c 56#64))), r24 := (.ld (.bin .add (.reg .x2) (.c 72#64))), r27 := (.ld (.bin .add (.reg .x2) (.c 96#64))) }, [], [.valid ⟨(some (.reg .x2)), 96#64⟩ 8, .valid ⟨(some (.reg .x2)), 72#64⟩ 8, .valid ⟨(some (.reg .x2)), 56#64⟩ 8, .valid ⟨(some (.reg .x2)), 48#64⟩ 8, .valid ⟨(some (.reg .x2)), 40#64⟩ 8, .valid ⟨(some (.reg .x2)), 32#64⟩ 8, .valid ⟨(some (.reg .x2)), 24#64⟩ 8, .valid ⟨(some (.reg .x2)), 16#64⟩ 8, .valid ⟨(some (.reg .x2)), 8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0#64⟩ 8]⟩, (.c 0x102c#64), .endOfCode, 11, 11⟩
theorem lfXSym : (symRun {} lfX 0x1000#64 30) = some lfXSym.res := by rfl
def lfInit : List (BitVec 32) := CODE_ht_leaf.take 22
abbrev lfInitSym.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r2 := (.bin .add (.reg .x2) (.c 0xffffffffffffff80#64)), r5 := (.c 0x1600#64), r6 := (.c 0x1780#64), r8 := (.reg .x10), r9 := (.reg .x11), r18 := (.reg .x12), r19 := (.reg .x13), r20 := (.reg .x14), r21 := (.reg .x15), r22 := (.reg .x16), r24 := (.c 0#64) }, [(⟨(some (.reg .x2)), 0xffffffffffffffe0#64⟩, (.reg .x27)), (⟨(some (.reg .x2)), 0xffffffffffffffc8#64⟩, (.reg .x24)), (⟨(some (.reg .x2)), 0xffffffffffffffb8#64⟩, (.reg .x22)), (⟨(some (.reg .x2)), 0xffffffffffffffb0#64⟩, (.reg .x21)), (⟨(some (.reg .x2)), 0xffffffffffffffa8#64⟩, (.reg .x20)), (⟨(some (.reg .x2)), 0xffffffffffffffa0#64⟩, (.reg .x19)), (⟨(some (.reg .x2)), 0xffffffffffffff98#64⟩, (.reg .x18)), (⟨(some (.reg .x2)), 0xffffffffffffff90#64⟩, (.reg .x9)), (⟨(some (.reg .x2)), 0xffffffffffffff88#64⟩, (.reg .x8)), (⟨(some (.reg .x2)), 0xffffffffffffff80#64⟩, (.reg .x1))], [.valid ⟨(some (.reg .x2)), 0xffffffffffffffe0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffc8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffb8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffb0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffa8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffa0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffff98#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffff90#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffff88#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffff80#64⟩ 8]⟩, (.c 0x1058#64), .endOfCode, 22, 22⟩
theorem lfInitSym : (symRun {} lfInit 0x1000#64 30) = some lfInitSym.res := by rfl
def lfN : List (BitVec 32) := (leafC4.drop 10).take 1
def lfR : List (BitVec 32) := (leafC5.drop 0).take 13
abbrev lfNSym.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.reg .x20) }, [], []⟩, (.c 0x1004#64), .endOfCode, 1, 1⟩
theorem lfNSym : (symRun {} lfN 0x1000#64 30) = some lfNSym.res := by rfl
abbrev lfRSym.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x8) (.c 12#64))
  let e1 : E := (.bin .or (.c 0x100#64) e0)
  let e2 : E := (.bin .sll (.reg .x18) (.c 16#64))
  let e3 : E := (.bin .or e1 e2)
  let e4 : E := (.bin .sll (.reg .x24) (.c 40#64))
  let e5 : E := (.bin .or e3 e4)
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r6 := e5, r7 := e4, r11 := (.c 64#64), r12 := (.c 0x1040#64) }, [(⟨(some (.reg .x10)), 8#64⟩, (.reg .x9)), (⟨(some (.reg .x10)), 0#64⟩, e5)], [.valid ⟨(some (.reg .x10)), 8#64⟩ 8, .valid ⟨(some (.reg .x10)), 0#64⟩ 8]⟩, (.c 0x1034#64), .endOfCode, 13, 13⟩
theorem lfRSym : (symRun {} lfR 0x1000#64 30) = some lfRSym.res := by rfl

section
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {F l tree lf sv : Nat} {cb : Word}
include hT

theorem lfP_spec (s : MachineState) (hpc : s.pc = T.ht_leaf) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128))
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 sv) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1))
    (ha6 : s.getReg .x16 = cb) :
    ∃ t, Steps image s 167 167 t ∧ t.pc = T.ht_leaf + 0x68#64 ∧ RegsPreserved leafAll s t ∧ MemEqOutside [(0x1600, 0x1780), (F, F + 104)] s t ∧
      LeafRegs t F l tree lf sv cb 0 ∧ t.getReg .x24 = 0#64 ∧ FrameSaved leafSave F s t ∧
      ∀ n, 0x1600 ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (BitVec.ofNat 64 n) = 0#64 := by
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := leafFrame F
  have st1 := symRun_reloc lfInitSym rfl (piece (off' := 0#64) hT.ht_leaf_s0 0 22 (by decide) rfl) s (by rw [hpc, BitVec.add_zero]) (by
    simp only [Result.obligs, lfInitSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]
    ((repeat' with_reducible apply And.intro); all_goals first | exact True.intro | (apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] <;> omega) | (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)))
  generalize hq : lfInitSym.res.pc.eval s + (T.ht_leaf + 0#64 - 0x1000#64) = q at st1
  have p1 : q = T.ht_leaf + 0x58#64 := hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [lfInitSym.res, E.eval]))
  have r1 : RegsPreserved leafAll s (lfInitSym.res.st.toState s q) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(F, F + 104)] s (lfInitSym.res.st.toState s q) := by
    apply Pk.SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfInitSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9] <;> rintro rfl <;>
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at ha' <;> omega
  have v1 : (lfInitSym.res.st.toState s q).getReg .x2 = BitVec.ofNat 64 F := by
    simp only [SymState.toState_getReg, lfInitSym.res, RegFile.get, E.eval, BinOp.eval, hsp, f0, Nat.add_zero]
  have sv1 : FrameSaved leafSave F s (lfInitSym.res.st.toState s q) := by
    simp only [FrameSaved, leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [SymState.toState_getMem, lfInitSym.res, memEval, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9] <;> ((repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega))); try rfl)
  have w1 : (lfInitSym.res.st.toState s q).getReg .x8 = s.getReg .x10 ∧ (lfInitSym.res.st.toState s q).getReg .x9 = s.getReg .x11 ∧
      (lfInitSym.res.st.toState s q).getReg .x18 = s.getReg .x12 ∧ (lfInitSym.res.st.toState s q).getReg .x19 = s.getReg .x13 ∧
      (lfInitSym.res.st.toState s q).getReg .x20 = s.getReg .x14 ∧ (lfInitSym.res.st.toState s q).getReg .x21 = s.getReg .x15 ∧
      (lfInitSym.res.st.toState s q).getReg .x22 = s.getReg .x16 ∧ (lfInitSym.res.st.toState s q).getReg .x24 = 0#64 ∧
      (lfInitSym.res.st.toState s q).getReg .x5 = BitVec.ofNat 64 0x1600 ∧ (lfInitSym.res.st.toState s q).getReg .x6 = BitVec.ofNat 64 0x1780 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have pc1 : (lfInitSym.res.st.toState s q).pc = T.ht_leaf + 0x58#64 := p1
  have st1' : Steps image s 22 22 (lfInitSym.res.st.toState s q) := st1
  clear st1 hq
  generalize lfInitSym.res.st.toState s q = t1 at *
  obtain ⟨w8, w9, w18, w19, w20, w21, w22, w24, w5, w6⟩ := w1
  -- zero loop
  have hz : CodeAt image (T.ht_leaf + 0x58#64) CODE_zeroLoop := piece (off' := 0x58#64) hT.ht_leaf_s0 22 3 (by decide) rfl
  obtain ⟨t2, st2, pc2, r2, z2, m2⟩ := zeroLoop_spec hz 0x1600 0x1780 (by decide) (by decide) (by decide) (by decide)
    47 0x1600 (by decide) le_rfl (by decide) t1 pc1 w5 w6
  have st3 := symRun_reloc lfZSym rfl (piece (off' := 0x64#64) hT.ht_leaf_s0 25 1 (by decide) rfl) t2 (by rw [pc2, BitVec.add_assoc]; rfl)
    (by simp [Result.obligs, lfZSym.res, Oblig.all])
  generalize hq : lfZSym.res.pc.eval t2 + (T.ht_leaf + 0x64#64 - 0x1000#64) = q3 at st3
  have r3 : RegsPreserved [.x27] t2 (lfZSym.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have m3 := SymState.memEq_of_nil (st := lfZSym.res.st) rfl t2 q3
  have k : ∀ r, r ∉ [Reg.x27, .x5] → (lfZSym.res.st.toState t2 q3).getReg r = t1.getReg r := fun r hr =>
    (r3 r (fun h => hr (by simp_all))).trans (r2 r (fun h => hr (by simp_all)))
  refine ⟨_, Steps.of_eq ((st1'.trans st2).trans st3) (by simp [lfZSym.res]) (by simp [lfZSym.res]), hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [lfZSym.res, E.eval])),
    (r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide), fun a ha => ?_,
    ⟨(k _ (by decide)).trans v1, (k _ (by decide)).trans (w8.trans ha0), (k _ (by decide)).trans (w9.trans ha1), (k _ (by decide)).trans (w18.trans ha2),
      (k _ (by decide)).trans (w19.trans ha3), (k _ (by decide)).trans (w20.trans ha4), (k _ (by decide)).trans (w21.trans ha5),
      (k _ (by decide)).trans (w22.trans ha6), rfl⟩, (k _ (by decide)).trans w24,
    (sv1.keep m2 (by decide) (by omega) (by simp only [List.forall_mem_singleton]; omega) (by decide)).keep (rs := []) (fun a _ => m3 a) (by decide) (by omega)
      (by simp) (by decide), fun n h1 h2 h3 => (m3 _).trans (z2 n h1 h2 h3)⟩
  rw [m3, m2 a (by intro r hr; exact ha r (by simp_all)), m1 a (by intro r hr; exact ha r (by simp_all))]

/-- Exit. -/
theorem lfX_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x184#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hFhi : F + 128 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 12 12 t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x2 :: leafSave.map Prod.fst) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 128) ∧ ∀ p ∈ leafSave, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2)) := by
  unfold MEMORY_BYTES at hFhi
  have st1 := symRun_reloc lfXSym rfl (piece (off' := 0x184#64) hT.ht_leaf_s5 0 11 (by decide) rfl) s hpc (by
    simp only [Result.obligs, lfXSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp]
    ((repeat' with_reducible apply And.intro); all_goals first | exact True.intro | (apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] <;> omega) | (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)))
  have pc1 := bv_reloc_off T.ht_leaf 0x184#64 (lfXSym.res.pc.eval s) 0x1b0#64 (by simp [lfXSym.res, E.eval])
  have st2 := Steps.of_ret hT.ht_leaf_s5 11 rfl (lfXSym.res.st.toState s (lfXSym.res.pc.eval s + (T.ht_leaf + 0x184#64 - 0x1000#64)))
    (by rw [SymState.toState_pc, pc1, BitVec.add_assoc]; rfl)
  refine ⟨_, st1.trans st2, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := .x2 :: leafSave.map Prod.fst) rfl s _ r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, lfXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]
  · simp only [leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC,
      SymState.toState_getReg, lfXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]

/-- `fold_buf`, then the header of the leaf hash. -/
theorem lfQ_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x140#64) (h : LeafRegs s F l tree lf sv cb (htL l)) (hl : l < 4) (hlf : lf < 4096)
    (hm : Nat) (hhm : hm < 2 ^ 24) (h24 : s.getReg .x24 >>> (htL l - 3) = BitVec.ofNat 64 hm) :
    ∃ t, Steps image s 22 22 t ∧ t.pc = T.ht_leaf + 0x17c#64 ∧ RegsPreserved (.x24 :: callerClob) s t ∧ MemEqOutside [(0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)] s t ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) ∧ t.getReg .x11 = BitVec.ofNat 64 (64 * 1) ∧ t.getReg .x12 = ADDR_HOUT ∧
      t.getMem (BitVec.ofNat 64 (0x15d0 + 16 * htL l)) = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 hm ∧ t.getMem (BitVec.ofNat 64 (0x15d8 + 16 * htL l)) = BitVec.ofNat 64 tree := by
  obtain ⟨hL1, hL2, -⟩ := htL_bd hl
  have a1 := symRun_reloc lfNSym rfl (piece (off' := 0x140#64) hT.ht_leaf_s4 10 1 (by decide) rfl) s hpc (by simp [Result.obligs, lfNSym.res, Oblig.all])
  have p1 : lfNSym.res.pc.eval s + (T.ht_leaf + 0x140#64 - 0x1000#64) = T.ht_leaf + 0x144#64 := bv_reloc_off _ _ _ _ (by simp [lfNSym.res, E.eval])
  rw [p1] at a1
  have r1 : RegsPreserved [.x10] s (lfNSym.res.st.toState s (T.ht_leaf + 0x144#64)) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (lfNSym.res.st.toState s (T.ht_leaf + 0x144#64)).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have x1 : (lfNSym.res.st.toState s (T.ht_leaf + 0x144#64)).getReg .x10 = BitVec.ofNat 64 (htL l) := by
    simp only [SymState.toState_getReg, lfNSym.res, RegFile.get, E.eval, BinOp.eval, h.r20, BitVec.add_zero]
  have q1 : (lfNSym.res.st.toState s (T.ht_leaf + 0x144#64)).pc = T.ht_leaf + 0x144#64 := rfl
  generalize lfNSym.res.st.toState s (T.ht_leaf + 0x144#64) = s1 at *
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := call_step hT.ht_leaf_c5 s1 q1
  obtain ⟨s3, a3, x10, x24, p3, r3, m3⟩ := hT.fold.buf s2 (htL l) p2 (by omega) hL2 ((r2 _ (by decide)).trans x1)
  rw [ra2, BitVec.add_assoc] at p3
  have R3 : RegsPreserved (.x24 :: callerClob) s s3 := ((r1.trans r2 (by decide) (by decide) : RegsPreserved (.x24 :: callerClob) s s2)).trans r3 (fun _ h => h) (by decide)
  have M3 : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  have y24 : s3.getReg .x24 = BitVec.ofNat 64 hm := by rw [x24, r2 _ (by decide), r1 _ (by decide), h24]
  have y8 : s3.getReg .x8 = BitVec.ofNat 64 l := (R3 _ (by decide)).trans h.r8
  have y9 : s3.getReg .x9 = BitVec.ofNat 64 tree := (R3 _ (by decide)).trans h.r9
  have y18 : s3.getReg .x18 = BitVec.ofNat 64 lf := (R3 _ (by decide)).trans h.r18
  have e8 : (BitVec.ofNat 64 (0x15d0 + 16 * htL l) + 8#64 : Word) = BitVec.ofNat 64 (0x15d8 + 16 * htL l) := by rw [← BitVec.ofNat_add]; congr 1; omega
  have a4 := symRun_reloc lfRSym rfl (piece (off' := 0x148#64) hT.ht_leaf_s6 0 13 (by decide) rfl) s3 p3 (by
    simp only [Result.obligs, lfRSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, x10, e8, BitVec.add_zero]
    ((repeat' with_reducible apply And.intro); all_goals first | exact True.intro | (apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] <;> omega) | (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)))
  refine ⟨_, ((a1.trans a2).trans a3).trans a4, bv_reloc_off _ _ _ _ (by simp [lfRSym.res, E.eval]), R3.trans (SymState.regsPreserved (clob := callerClob) rfl s3 _) (fun _ h => h) (by decide), fun a ha => ?_,
    rfl, ?_, rfl, rfl, ?_, ?_⟩
  · rw [← M3]
    refine Pk.SymState.memEqOutside (ranges := [(0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)]) s3 _ ?_ a ha
    intro kv hkv a ha
    simp only [lfRSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, x10, e8, BitVec.add_zero] <;> rintro rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at ha' <;> omega
  · simp only [SymState.toState_getReg, lfRSym.res, RegFile.get, E.eval, x10]
  · rw [← packHdr0_wotsLeaf l lf hm (by omega) hlf hhm, ← y8, ← y18, ← y24]
    simp only [SymState.toState_getMem, lfRSym.res, memEval, Addr.eval, E.eval, BinOp.eval, x10, e8, BitVec.add_zero]
    ((repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega))); try rfl)
  · simp only [SymState.toState_getMem, lfRSym.res, memEval, Addr.eval, E.eval, BinOp.eval, y9, x10, e8, BitVec.add_zero]
    ((repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega))); try rfl)

end

#print axioms lfP_spec
#print axioms lfQ_spec

end Alias29.Images.FieldTree
