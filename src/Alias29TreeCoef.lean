import Alias29TreePrf
/- Adapted from 2756 Match/Machine/TreeLeafField and S2795/Machine helpers. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme
open Pk (bv_ult_eq memEval_eq_of_ne)
open Alias29.Images.Tree (htN)
def SkSeedInMem (s : MachineState) (skSeed : BitVec 128) : Prop :=
  s.getMem 0x10#64 = skSeed.extractLsb' 0 64 ∧
  s.getMem 0x18#64 = skSeed.extractLsb' 64 64
theorem SkSeedInMem.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {skSeed : BitVec 128}
    (hm : MemEqOutside ranges s t) (hsk : SkSeedInMem s skSeed)
    (h0 : ∀ r ∈ ranges, 0x10 < r.1 ∨ r.2 ≤ 0x10)
    (h8 : ∀ r ∈ ranges, 0x18 < r.1 ∨ r.2 ≤ 0x18) :
    SkSeedInMem t skSeed :=
  ⟨(hm 0x10#64 h0).trans hsk.1, (hm 0x18#64 h8).trans hsk.2⟩
private theorem add_zero_mod_mul' (a m b : Nat) : a + (0 % m) * b = a := by simp

theorem packHdr0_or_fields (tag kind layer idx1 idx2 hiMask : Nat)
    (htag : tag < 256) (hkind : kind < 16) (hlayer : layer < 16)
    (hi1 : idx1 < 4096) (hi2 : idx2 < 32) (hhi : hiMask < 2 ^ 24) :
    ((BitVec.ofNat 64 tag ||| (BitVec.ofNat 64 kind <<< 8)) |||
      (BitVec.ofNat 64 layer <<< 12)) |||
      (BitVec.ofNat 64 idx1 <<< 16) |||
      (BitVec.ofNat 64 idx2 <<< 28) |||
      (BitVec.ofNat 64 hiMask <<< 40) =
      packHdr0 tag kind layer idx1 idx2 0 hiMask := by
  have h1 : BitVec.ofNat 64 tag ||| (BitVec.ofNat 64 kind <<< 8) =
      BitVec.ofNat 64 (tag + kind * 2 ^ 8) :=
    bv_or_shift_eq_add htag (by decide) (by omega)
  have h2 : BitVec.ofNat 64 (tag + kind * 2 ^ 8) ||| (BitVec.ofNat 64 layer <<< 12) =
      BitVec.ofNat 64 (tag + kind * 2 ^ 8 + layer * 2 ^ 12) :=
    bv_or_shift_eq_add (by omega) (by decide) (by omega)
  have h3 : BitVec.ofNat 64 (tag + kind * 2 ^ 8 + layer * 2 ^ 12) ||| (BitVec.ofNat 64 idx1 <<< 16) =
      BitVec.ofNat 64 (tag + kind * 2 ^ 8 + layer * 2 ^ 12 + idx1 * 2 ^ 16) :=
    bv_or_shift_eq_add (by omega) (by decide) (by omega)
  have h4lt : idx2 * 2 ^ 28 < 2 ^ 64 := by
    have ha : idx2 * 2 ^ 28 < 2 ^ 5 * 2 ^ 28 := Nat.mul_lt_mul_of_pos_right hi2 (Nat.pow_pos (by decide))
    have hb : (2 : Nat) ^ 5 * 2 ^ 28 ≤ 2 ^ 64 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide)
    exact lt_of_lt_of_le ha hb
  have h4 : BitVec.ofNat 64 (tag + kind * 2 ^ 8 + layer * 2 ^ 12 + idx1 * 2 ^ 16) ||| (BitVec.ofNat 64 idx2 <<< 28) =
      BitVec.ofNat 64 (tag + kind * 2 ^ 8 + layer * 2 ^ 12 + idx1 * 2 ^ 16 + idx2 * 2 ^ 28) :=
    bv_or_shift_eq_add (by omega) (by decide) h4lt
  have h5a : tag + kind * 2 ^ 8 + layer * 2 ^ 12 + idx1 * 2 ^ 16 + idx2 * 2 ^ 28 < 2 ^ 40 := by
    have : tag + kind * 2 ^ 8 + layer * 2 ^ 12 + idx1 * 2 ^ 16 + idx2 * 2 ^ 28 < 2 ^ 33 := by omega
    exact lt_trans this (Nat.pow_lt_pow_right (by decide) (by decide))
  have h5b : hiMask * 2 ^ 40 < 2 ^ 64 := by
    have h64 : (2 : Nat) ^ 64 = 2 ^ 24 * 2 ^ 40 := by rw [← pow_add]
    have hmul : hiMask * 2 ^ 40 < 2 ^ 24 * 2 ^ 40 :=
      Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by decide : 0 < 2))
    linarith
  have h5 := bv_or_shift_eq_add h5a (by decide) h5b
  rw [h1, h2, h3, h4, h5]
  unfold packHdr0
  apply congrArg (BitVec.ofNat 64)
  rw [Nat.mod_eq_of_lt htag, Nat.mod_eq_of_lt hkind, Nat.mod_eq_of_lt hlayer,
    Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2, Nat.mod_eq_of_lt hhi, add_zero_mod_mul']

theorem packHdr0_prfHt (layer lf pair : Nat) (hly : layer < 16) (hlf : lf < 4096) (hp : pair < 32) :
    ((1#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 lf <<< 16)) |||
      (BitVec.ofNat 64 pair <<< 28) = packHdr0 TAG_PRF 0 layer lf pair 0 0 := by
  have h := packHdr0_or_fields TAG_PRF 0 layer lf pair 0 (by decide) (by decide) hly hlf hp (by decide)
  simpa [TAG_PRF] using h
def grpLeaves (l g : Nat) : Nat := min 12 (htN l - 12 * g)
def grpCalls (l g : Nat) : Nat := grpLeaves l g + 1
def grpCoefs (l g : Nat) : Nat := 2 * grpLeaves l g + 1
def nGrps (l : Nat) : Nat := (htN l + 11) / 12
def coefsM (seed : BitVec 128) (l tree g : Nat) : OracleComp HashSpec (List Nat) := do
  let as ← seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (grpCalls l g) 0
  pure (coefsOf (grpCoefs l g) (joinAns as))
private def cfA1 : List (BitVec 32) := coefsC.take 13
private def cfA2 : List (BitVec 32) := (coefsC.drop 13).take 1
private def cfA3 : List (BitVec 32) := (coefsC.drop 14).take 25
private def cfE : List (BitVec 32) := (coefsC.drop 70).take 9
abbrev cfSymA1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .mul (.reg .x12) (.c 12#64))
  let e1 : E := (.bin .sub (.reg .x13) e0)
  ⟨⟨{ RegFile.init with r2 := (.bin .add (.reg .x2) (.c 0xffffffffffffffb0#64)), r5 := (.c 12#64), r6 := e0, r13 := e1 }, [(⟨(some (.reg .x2)), 0xfffffffffffffff0#64⟩, (.reg .x23)), (⟨(some (.reg .x2)), 0xffffffffffffffe8#64⟩, (.reg .x22)), (⟨(some (.reg .x2)), 0xffffffffffffffe0#64⟩, (.reg .x21)), (⟨(some (.reg .x2)), 0xffffffffffffffd8#64⟩, (.reg .x20)), (⟨(some (.reg .x2)), 0xffffffffffffffd0#64⟩, (.reg .x19)), (⟨(some (.reg .x2)), 0xffffffffffffffc8#64⟩, (.reg .x18)), (⟨(some (.reg .x2)), 0xffffffffffffffc0#64⟩, (.reg .x9)), (⟨(some (.reg .x2)), 0xffffffffffffffb0#64⟩, (.reg .x1))], [.valid ⟨(some (.reg .x2)), 0xfffffffffffffff0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffe8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffe0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffd8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffd0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffc8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffc0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffb0#64⟩ 8]⟩, (.ite .ltu e1 (.c 12#64) (.c 0x1038#64) (.c 0x1034#64)), .branch, 13, 16⟩
theorem cfSymA1 : (symRun {} cfA1 0x1000#64 30) = some cfSymA1.res := by rfl
abbrev cfSymA2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r13 := (.reg .x5) }, [], []⟩, (.c 0x1004#64), .endOfCode, 1, 1⟩
theorem cfSymA2 : (symRun {} cfA2 0x1000#64 30) = some cfSymA2.res := by rfl
abbrev cfSymA3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x13) (.c 6#64))
  let e1 : E := (.bin .add (.reg .x14) e0)
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r6 := (.bin .or (.bin .or (.bin .sll (.reg .x10) (.c 12#64)) (.bin .sll (.reg .x12) (.c 16#64))) (.c 1#64)), r7 := (.c 0x10000000#64), r10 := (.c 0x1000#64), r11 := (.c 64#64), r12 := (.c 0x4000#64), r16 := (.c 0x1000#64), r18 := (.c 0x4000#64), r19 := (.reg .x14), r20 := (.bin .add e1 (.c 32#64)) }, [(⟨none, 0x1038#64⟩, (.c 0#64)), (⟨none, 0x1030#64⟩, (.c 0#64)), (⟨none, 0x1028#64⟩, (.c 0#64)), (⟨none, 0x1020#64⟩, (.c 0#64)), (⟨none, 0x1018#64⟩, (.ld (.c 24#64))), (⟨none, 0x1010#64⟩, (.ld (.c 16#64))), (⟨none, 0x1008#64⟩, (.reg .x11)), (⟨(some (.reg .x14)), 0x320#64⟩, e1)], [.ne ⟨none, 24#64⟩ ⟨(some (.reg .x14)), 0x320#64⟩, .ne ⟨none, 16#64⟩ ⟨(some (.reg .x14)), 0x320#64⟩, .valid ⟨(some (.reg .x14)), 0x320#64⟩ 8]⟩, (.c 0x1064#64), .endOfCode, 25, 25⟩
theorem cfSymA3 : (symRun { noAlias := true } cfA3 0x1000#64 30) = some cfSymA3.res := by rfl
abbrev cfSymE.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.ld (.reg .x2)), r2 := (.bin .add (.reg .x2) (.c 80#64)), r9 := (.ld (.bin .add (.reg .x2) (.c 16#64))), r18 := (.ld (.bin .add (.reg .x2) (.c 24#64))), r19 := (.ld (.bin .add (.reg .x2) (.c 32#64))), r20 := (.ld (.bin .add (.reg .x2) (.c 40#64))), r21 := (.ld (.bin .add (.reg .x2) (.c 48#64))), r22 := (.ld (.bin .add (.reg .x2) (.c 56#64))), r23 := (.ld (.bin .add (.reg .x2) (.c 64#64))) }, [], [.valid ⟨(some (.reg .x2)), 64#64⟩ 8, .valid ⟨(some (.reg .x2)), 56#64⟩ 8, .valid ⟨(some (.reg .x2)), 48#64⟩ 8, .valid ⟨(some (.reg .x2)), 40#64⟩ 8, .valid ⟨(some (.reg .x2)), 32#64⟩ 8, .valid ⟨(some (.reg .x2)), 24#64⟩ 8, .valid ⟨(some (.reg .x2)), 16#64⟩ 8, .valid ⟨(some (.reg .x2)), 0#64⟩ 8]⟩, (.c 0x1024#64), .endOfCode, 9, 9⟩
theorem cfSymE : (symRun {} cfE 0x1000#64 30) = some cfSymE.res := by rfl
private theorem cfIndA1 : allPcIndep cfA1 = true := rfl
private theorem cfIndA2 : allPcIndep cfA2 = true := rfl
private theorem cfIndA3 : allPcIndep cfA3 = true := rfl
private theorem cfIndE : allPcIndep cfE = true := rfl

/-- A word that a block stored at a fixed address. -/
theorem read_abs (st : SymState) (s : MachineState) (pc : Word) (off : Word) {v : E} (h : readMem {} ⟨none, off⟩ st.mem = some (v, [])) :
    (st.toState s pc).getMem off = v.eval s := by
  rw [SymState.toState_getMem]; exact readMem_sound h s (by simp)

/-- The registers of `s` that `coefs` saved below its stack pointer. -/
def Saved (s t : MachineState) : Prop :=
  t.getMem (s.getReg .x2 + 18446744073709551536#64) = s.getReg .x1 ∧ t.getMem (s.getReg .x2 + 18446744073709551552#64) = s.getReg .x9 ∧
  t.getMem (s.getReg .x2 + 18446744073709551560#64) = s.getReg .x18 ∧ t.getMem (s.getReg .x2 + 18446744073709551568#64) = s.getReg .x19 ∧
  t.getMem (s.getReg .x2 + 18446744073709551576#64) = s.getReg .x20 ∧ t.getMem (s.getReg .x2 + 18446744073709551584#64) = s.getReg .x21 ∧
  t.getMem (s.getReg .x2 + 18446744073709551592#64) = s.getReg .x22 ∧ t.getMem (s.getReg .x2 + 18446744073709551600#64) = s.getReg .x23

/-- Saves the registers and computes the number of leaves of the group. -/
theorem cf_save {image : Image} {p : Word} (hc : CodeAt image p coefsC) (s : MachineState) (hpc : s.pc = p) (g H : Nat) (hg : 12 * g < H) (hH : H ≤ 1024)
    (hsp : StackOK s 80) (h12 : s.getReg .x12 = BitVec.ofNat 64 g) (h13 : s.getReg .x13 = BitVec.ofNat 64 H) :
    ∃ t k, k ≤ 14 ∧ Steps image s k (k + 3) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 14) ∧ RegsPreserved [.x2, .x5, .x6, .x13] s t ∧
      t.getReg .x2 = s.getReg .x2 + 18446744073709551536#64 ∧ t.getReg .x13 = BitVec.ofNat 64 (min 12 (H - 12 * g)) ∧ Saved s t ∧ MemEqOutside [stk s 80] s t := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  have s1 := symRun_reloc cfSymA1 cfIndA1 (by have h := CodeAt.sub hc 0 13 (by decide); rwa [show p + BitVec.ofNat 64 (4 * 0) = p from BitVec.add_zero p] at h) s hpc (by
    simp only [Result.obligs, cfSymA1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> simp only [wadd, wof] <;> omega))
  have hd : BitVec.ofNat 64 H - BitVec.ofNat 64 g * 12#64 = BitVec.ofNat 64 (H - 12 * g) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have r1 : RegsPreserved [.x2, .x5, .x6, .x13] s (cfSymA1.res.st.toState s (cfSymA1.res.pc.eval s + (p - 0x1000#64))) := SymState.regsPreserved rfl s _
  have v1 : (cfSymA1.res.st.toState s (cfSymA1.res.pc.eval s + (p - 0x1000#64))).getReg .x2 = s.getReg .x2 + 18446744073709551536#64 ∧
      (cfSymA1.res.st.toState s (cfSymA1.res.pc.eval s + (p - 0x1000#64))).getReg .x13 = BitVec.ofNat 64 (H - 12 * g) ∧
      (cfSymA1.res.st.toState s (cfSymA1.res.pc.eval s + (p - 0x1000#64))).getReg .x5 = 12#64 := by
    rw [← hd, ← h12, ← h13]; exact ⟨rfl, rfl, rfl⟩
  have w1 : Saved s (cfSymA1.res.st.toState s (cfSymA1.res.pc.eval s + (p - 0x1000#64))) :=
    ⟨read_reg _ s _ .x2 _ (v := .reg .x1) rfl, read_reg _ s _ .x2 _ (v := .reg .x9) rfl, read_reg _ s _ .x2 _ (v := .reg .x18) rfl,
      read_reg _ s _ .x2 _ (v := .reg .x19) rfl, read_reg _ s _ .x2 _ (v := .reg .x20) rfl, read_reg _ s _ .x2 _ (v := .reg .x21) rfl,
      read_reg _ s _ .x2 _ (v := .reg .x22) rfl, read_reg _ s _ .x2 _ (v := .reg .x23) rfl⟩
  have m1 : MemEqOutside [stk s 80] s (cfSymA1.res.st.toState s (cfSymA1.res.pc.eval s + (p - 0x1000#64))) := by
    refine Pk.SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h0 := hm _ (List.mem_singleton_self _)
    simp only [stk] at h0
    simp only [cfSymA1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval] <;> (intro h; replace h := congrArg BitVec.toNat h; simp only [wadd, wof] at h; omega)
  have p1 : (cfSymA1.res.st.toState s (cfSymA1.res.pc.eval s + (p - 0x1000#64))).pc = p + BitVec.ofNat 64 (4 * if H - 12 * g < 12 then 14 else 13) := by
    have e : (BitVec.ofNat 64 (H - 12 * g)).ult 12#64 = decide (H - 12 * g < 12) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]; rfl
    simp only [SymState.toState_pc, cfSymA1.res, E.eval, BinOp.eval, CmpOp.eval, h12, h13]
    rw [hd, e]
    simp only [decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_eq p _ _ rfl
  generalize cfSymA1.res.st.toState s (cfSymA1.res.pc.eval s + (p - 0x1000#64)) = t1 at *
  by_cases h4 : H - 12 * g < 12
  · rw [if_pos h4] at p1
    exact ⟨t1, 13, by omega, s1, p1, r1, v1.1, by rw [min_eq_right (by omega)]; exact v1.2.1, w1, m1⟩
  · rw [if_neg h4] at p1
    have s2 := symRun_reloc cfSymA2 cfIndA2 (CodeAt.sub hc 13 1 (by decide)) t1 p1 (by simp [Result.obligs, cfSymA2.res, Oblig.all])
    generalize hq2 : cfSymA2.res.pc.eval t1 + (p + BitVec.ofNat 64 (4 * 13) - 0x1000#64) = q2 at *
    have r2 : RegsPreserved [.x13] t1 (cfSymA2.res.st.toState t1 q2) := SymState.regsPreserved rfl t1 _
    have m2 := SymState.memEq_of_nil (st := cfSymA2.res.st) rfl t1 q2
    have e2 : (cfSymA2.res.st.toState t1 q2).getReg .x13 = t1.getReg .x5 := rfl
    have p2 : (cfSymA2.res.st.toState t1 q2).pc = p + BitVec.ofNat 64 (4 * 14) := hq2.symm.trans (bv_reloc_off p _ _ _ (by simp [cfSymA2.res, E.eval]))
    generalize cfSymA2.res.st.toState t1 q2 = t2 at *
    refine ⟨t2, 14, le_rfl, s1.trans s2, p2, r1.trans r2 (fun _ h => h) (by decide), (r2 _ (by decide)).trans v1.1, ?_, ?_, fun m hm => (m2 m).trans (m1 m hm)⟩
    · rw [min_eq_left (by omega), e2, v1.2.2]
    · simpa only [Saved, m2] using w1

/-- Writes the hash input block and the address of the last coefficient. -/
theorem cf_init {image : Image} {p : Word} (hc : CodeAt image p coefsC) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 14)) (seed : BitVec 128)
    (l tree g m : Nat) (dst : Word) (hl : l < 4) (hg : g < 4096) (hm : m ≤ 12) (hd8 : dst.toNat % 8 = 0) (hd1 : 0x41a0 ≤ dst.toNat) (hd2 : dst.toNat + 808 ≤ 0x200000)
    (hseed : SkSeedInMem s seed) (h10 : s.getReg .x10 = BitVec.ofNat 64 l) (h11 : s.getReg .x11 = BitVec.ofNat 64 tree) (h12 : s.getReg .x12 = BitVec.ofNat 64 g)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 m) (h14 : s.getReg .x14 = dst) :
    ∃ t, Steps image s 25 25 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 39) ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x16, .x18, .x19, .x20] s t ∧
      t.getReg .x6 = packHdr0 TAG_PRF 0 l g 0 0 0 ∧ PrfRegs t ∧ t.getReg .x12 = 0x4000#64 ∧ t.getReg .x18 = 0x4000#64 ∧ t.getReg .x19 = dst ∧
      t.getReg .x20 = BitVec.ofNat 64 (dst.toNat + 32 * (2 * m + 1)) ∧ PrfBuf t seed tree ∧ t.getMem (dst + 800#64) = dst + BitVec.ofNat 64 (32 * (2 * m)) ∧
      MemEqOutside [(0x1000, 0x1040), (dst.toNat + 800, dst.toNat + 808)] s t := by
  have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
  have hA : ∀ k : Nat, k < 0x41a0 → BitVec.ofNat 64 k ≠ dst + 800#64 := fun k hk h => by
    replace h := congrArg BitVec.toNat h; simp only [wadd, wof] at h; omega
  have s1 := symRun_reloc cfSymA3 cfIndA3 (CodeAt.sub hc 14 25 (by decide)) s hpc (by
    simp only [Result.obligs, cfSymA3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h14]
    exact ⟨hA 24 (by decide), hA 16 (by decide), by (apply accessValid_of_nat <;> simp only [wadd, wof] <;> omega)⟩)
  have e6 : BitVec.ofNat 64 m <<< 6 = BitVec.ofNat 64 (32 * (2 * m)) := by
    rw [bv_shl_ofNat_eq m 6 (by decide) (by omega)]; congr 1; omega
  generalize hq1 : cfSymA3.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 14) - 0x1000#64) = q1 at *
  refine ⟨_, s1, hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [cfSymA3.res, E.eval])), SymState.regsPreserved rfl s _, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, h14, ?_, ?_, ?_, ?_⟩
  · rw [← packHdr0_prfHt l g 0 (by omega) hg (by decide), ← h10, ← h12]
    simp only [SymState.toState_getReg, cfSymA3.res, RegFile.get, E.eval, BinOp.eval]
    rw [show (12#64 : Word).toNat % 64 = 12 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl, show (BitVec.ofNat 64 0 : Word) <<< 28 = 0#64 from rfl, BitVec.or_zero,
      BitVec.or_comm, BitVec.or_assoc]
  · simp only [SymState.toState_getReg, cfSymA3.res, RegFile.get, E.eval, BinOp.eval, h13, h14]
    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, e6]
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  · refine ⟨(read_abs _ s _ _ (v := .reg .x11) rfl).trans h11, (read_abs _ s _ _ (v := .ld (.c 16#64)) rfl).trans hseed.1,
      (read_abs _ s _ _ (v := .ld (.c 24#64)) rfl).trans hseed.2, read_abs _ s _ _ (v := .c 0#64) rfl, read_abs _ s _ _ (v := .c 0#64) rfl,
      read_abs _ s _ _ (v := .c 0#64) rfl, read_abs _ s _ _ (v := .c 0#64) rfl⟩
  · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x14), 800#64⟩) (ws := cfSymA3.res.st.mem) rfl s (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro o (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [Oblig.holds, Addr.eval, E.eval, h14] <;> exact (hA _ (by decide)).symm)
    simp only [Addr.eval, E.eval, BinOp.eval, h13, h14] at h
    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, e6] at h
    rw [SymState.toState_getMem]; exact h
  · refine Pk.SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    simp only [cfSymA3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, h14] <;> (intro h; replace h := congrArg BitVec.toNat h; simp only [wadd, wof] at h; omega)

/-- Restores the registers and returns. -/
theorem cf_exit {image : Image} {p : Word} (hc : CodeAt image p coefsC) (s0 s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 70)) (hsp : StackOK s0 80)
    (h2 : s.getReg .x2 = s0.getReg .x2 + 18446744073709551536#64) (hS : Saved s0 s) :
    ∃ t, Steps image s 10 10 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23] s t ∧
      (∀ r ∈ [Reg.x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s0.getReg r) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  obtain ⟨w1, w9, w18, w19, w20, w21, w22, w23⟩ := hS
  have s1 := symRun_reloc cfSymE cfIndE (CodeAt.sub hc 70 9 (by decide)) s hpc (by
    simp only [Result.obligs, cfSymE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> simp only [wadd, wof] <;> omega))
  generalize hq1 : cfSymE.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 70) - 0x1000#64) = q1 at *
  have v1 : ∀ r ∈ [Reg.x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23], (cfSymE.res.st.toState s q1).getReg r = s0.getReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [SymState.toState_getReg, cfSymE.res, RegFile.get, E.eval, BinOp.eval, h2, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, w1, w9, w18, w19, w20, w21, w22, w23]
  have r1 : RegsPreserved [.x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23] s (cfSymE.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := cfSymE.res.st) rfl s q1
  have p1 : (cfSymE.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 79) := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [cfSymE.res, E.eval]))
  generalize cfSymE.res.st.toState s q1 = t1 at *
  refine ⟨_, (s1.trans (Steps.of_ret hc 79 rfl t1 p1)).of_eq rfl rfl, ?_, fun r hr => MachineState.getReg_setPC.trans (r1 r hr),
    fun r hr => MachineState.getReg_setPC.trans (v1 r hr), m1⟩
  change t1.getReg .x1 &&& ~~~1#64 = _
  rw [v1 _ (by simp)]

theorem Saved.frame {s0 s t : MachineState} {rs : List (Nat × Nat)} (hsp : StackOK s0 80) (h : Saved s0 s) (hm : MemEqOutside rs s t)
    (hr : ∀ r ∈ rs, r.2 ≤ 0x200000) : Saved s0 t := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  have key : ∀ k : Nat, 18446744073709551536 ≤ k → k < 18446744073709551616 → t.getMem (s0.getReg .x2 + BitVec.ofNat 64 k) = s.getMem (s0.getReg .x2 + BitVec.ofNat 64 k) :=
    fun k h1 h2 => hm _ fun r hr' => by have := hr r hr'; simp only [wadd, wof]; omega
  obtain ⟨w1, w9, w18, w19, w20, w21, w22, w23⟩ := h
  exact ⟨(key _ (by decide) (by decide)).trans w1, (key _ (by decide) (by decide)).trans w9, (key _ (by decide) (by decide)).trans w18,
    (key _ (by decide) (by decide)).trans w19, (key _ (by decide) (by decide)).trans w20, (key _ (by decide) (by decide)).trans w21,
    (key _ (by decide) (by decide)).trans w22, (key _ (by decide) (by decide)).trans w23⟩

theorem coefsOf_lt : ∀ n X, ∀ x ∈ coefsOf n X, x < P_F
  | 0, _, _, h => by simp [coefsOf] at h
  | n + 1, X, x, h => by
    rw [coefsOf, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.mod_lt _ (by norm_num [P_F])
    · exact coefsOf_lt n _ x h


#print axioms cf_init

end Alias29.Images.FieldTree
