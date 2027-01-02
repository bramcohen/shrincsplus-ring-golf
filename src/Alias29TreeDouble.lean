import Alias29TreeLeafSim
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
abbrev KIND_REP : Nat := 8
def CODE_hout_nodem := unpack 32 13 Sections.CODE_hout_nodem
def houtNodeC1Clob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12]
def HoutAt (s : MachineState) (ans : BitVec 256) : Prop := ∀ i < 4, s.getMem (ADDR_HOUT + BitVec.ofNat 64 (8 * i)) = ans.extractLsb' (64 * i) 64
private def hnmBlk : List (BitVec 32) := CODE_hout_nodem.take 12
abbrev hnmSym.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.c 0x1050#64))
  let e1 : E := (.bin .remu e0 (.c 131#64))
  let e2 : E := (.bin .sll e1 (.c 56#64))
  ⟨⟨{ RegFile.init with r5 := (.c 0x1040#64), r6 := e2, r7 := (.c 131#64), r10 := (.ld (.c 0x1040#64)), r11 := (.bin .or (.bin .srl (.bin .sll (.ld (.c 0x1048#64)) (.c 8#64)) (.c 8#64)) e2), r12 := (.c 0#64) }, [], []⟩, (.c 0x1030#64), .endOfCode, 12, 15⟩
theorem hnmSym : (symRun {} hnmBlk 0x1000#64 20) = some hnmSym.res := by rfl
private theorem hnmIndep : allPcIndep hnmBlk = true := rfl
private theorem hnmPres : regFilePreserved houtNodeC1Clob hnmSym.res.st.regs = true := rfl
private theorem hnmMemNil : hnmSym.res.st.mem = [] := rfl

theorem houtNodeM_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_nodem) (s : MachineState) (hpc : s.pc = base)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      Steps image s 13 16 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image base hnmBlk := by
    simpa [hnmBlk] using CodeAt.sub hcode 0 12 (by decide)
  have hobl : hnmSym.res.obligs s := by simp [Result.obligs, hnmSym.res, Oblig.all]
  have hst := symRun_reloc hnmSym hnmIndep hsub s hpc hobl
  set u := hnmSym.res.st.toState s (hnmSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 12) := by
    simp only [hu, SymState.toState_pc, hnmSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hret := Steps.of_ret hcode 12 rfl u hupc
  have hregs : RegsPreserved houtNodeC1Clob s u := SymState.regsPreserved hnmPres s _
  obtain ⟨hp0, hp1, hp2⟩ := merkleNodeOf_parts ans
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp [hu, hnmSym.res, RegFile.get, E.eval, ADDR_HOUT, hm0, hp0]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hnmSym.res, RegFile.get,
      E.eval, BinOp.eval]
    change (((s.getMem (ADDR_HOUT + 8#64) <<< 8) >>> 8) |||
      ((rv64_remu (s.getMem (ADDR_HOUT + 16#64)) 131#64) <<< 56)) = _
    rw [hm8, hm16]; exact hp1.symm
  · simp [hu, hnmSym.res, RegFile.get, E.eval, hp2]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hnmMemNil s _ a
def DBL : Nat → Bool | _ => true
/-- 1 on a doubled layer, else 0: the extra call of a leaf. -/
def dblN (l : Nat) : Nat := bif DBL l then 1 else 0
/-- Low bits of a leaf. -/
def leafLo (l : Nat) : Nat := bif DBL l then 119 else 120
def LEAF_RADIX (l : Nat) : Nat := bif DBL l then HI_A * 2 ^ 119 else MERKLE_RADIX
def InLeaf (l : Nat) (x : Node) : Prop := x.toNat < LEAF_RADIX l
instance (l : Nat) (x : Node) : Decidable (InLeaf l x) := inferInstanceAs (Decidable (x.toNat < LEAF_RADIX l))
/-- The leaf node: `merkleNodeOf` on a single layer, 119 low bits on a doubled one. -/
def leafNodeOf (l : Nat) (ans : BitVec 256) : Node :=
  bif DBL l then BitVec.ofNat 129 ((ans.extractLsb' 0 119).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 119) else merkleNodeOf ans

theorem leafLo_le (l : Nat) : leafLo l ≤ 120 := by unfold leafLo; cases DBL l <;> decide
theorem leafRadix_eq (l : Nat) : LEAF_RADIX l = HI_A * 2 ^ leafLo l := by unfold LEAF_RADIX leafLo; cases DBL l <;> rfl
theorem leafRadix_le (l : Nat) : LEAF_RADIX l ≤ MERKLE_RADIX := by unfold LEAF_RADIX; cases DBL l <;> decide
theorem InLeaf.inMerkle {l : Nat} {x : Node} (h : InLeaf l x) : InMerkle x := lt_of_lt_of_le h (leafRadix_le l)
theorem leafNodeOf_toNat (l : Nat) (ans : BitVec 256) :
    (leafNodeOf l ans).toNat = (ans.extractLsb' 0 (leafLo l)).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ leafLo l := by
  have key : ∀ k ≤ 120, (BitVec.ofNat 129 ((ans.extractLsb' 0 k).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ k)).toNat =
      (ans.extractLsb' 0 k).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ k := fun k hk => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have h1 := (ans.extractLsb' 0 k).isLt
    have h2 : (ans.extractLsb' 128 64).toNat % HI_A + 1 ≤ 131 := Nat.mod_lt _ (by decide)
    have h3 := Nat.mul_le_mul_right (2 ^ k) h2
    have h4 : 131 * 2 ^ k ≤ 131 * 2 ^ 120 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)
    rw [Nat.succ_mul] at h3
    have : 131 * 2 ^ 120 < 2 ^ 129 := by decide
    omega
  unfold leafNodeOf leafLo; cases DBL l
  · exact key 120 le_rfl
  · exact key 119 (by decide)
theorem inLeaf_leafNodeOf (l : Nat) (ans : BitVec 256) : InLeaf l (leafNodeOf l ans) := by
  unfold InLeaf; rw [leafNodeOf_toNat, leafRadix_eq]
  have h1 := (ans.extractLsb' 0 (leafLo l)).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_A + 1 ≤ HI_A := Nat.mod_lt _ (by decide)
  have h3 := Nat.mul_le_mul_right (2 ^ leafLo l) h2
  rw [Nat.succ_mul] at h3
  change _ < HI_A * 2 ^ leafLo l
  omega
def wireRep (kind layer word1 idx1 idx2 j : Nat) (x : BitVec 256) : Query :=
  mkQuery 1 (by decide) fun w =>
    if w = 0 then packHdr0 TAG_CIRCUIT (kind + KIND_REP) layer idx1 idx2 j 0
    else if w = 1 then BitVec.ofNat 64 word1
    else if w = 2 then x.extractLsb' 0 64
    else if w = 3 then x.extractLsb' 64 64
    else if w = 4 then x.extractLsb' 128 64
    else if w = 5 then x.extractLsb' 192 64
    else 0
/-- Leaf hash over the 3 absorbing ends: 1 SHA-256 block. -/
def wireFoldLeaf (l tree lf : Nat) (es : List Node) : Query := wireCircuit 1 (by decide) KIND_WOTS_LEAF l tree lf 0 0 es
/-- Second call of a doubled leaf: one block with the address of the leaf and the first answer (kind `KIND_WOTS_LEAF + 8`). -/
def wireLeaf2 (l tree lf : Nat) (x : BitVec 256) : Query := wireRep KIND_WOTS_LEAF l tree lf 0 0 x
/-- The leaf node from the answer of the leaf hash: on a doubled layer (`DBL l`) the answer is hashed once more. -/
def leafFinM (l tree lf : Nat) (ans : BitVec 256) : OracleComp HashSpec Node :=
  bif DBL l then hQuery (wireLeaf2 l tree lf ans) >>= fun a => pure (leafNodeOf l a) else pure (leafNodeOf l ans)
theorem ofNat_valid {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ 0x1000000) : accessValid (BitVec.ofNat 64 a) 8 = true :=
  accessValid_of_align8 h8 hhi

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => by
  have := congrArg BitVec.toNat e
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this
  exact h this
theorem hdr_rep (l lf : Nat) (hl : l < 16) (hlf : lf < 4096) :
    ((BitVec.ofNat 64 l <<< 4 ||| 9#64) <<< 8) ||| (BitVec.ofNat 64 lf <<< 16) = packHdr0 TAG_CIRCUIT (KIND_WOTS_LEAF + KIND_REP) l lf 0 0 0 := by
  have h1 : BitVec.ofNat 64 l <<< 4 ||| 9#64 = BitVec.ofNat 64 (9 + l * 2 ^ 4) := by
    rw [BitVec.or_comm]; exact bv_or_shift_eq_add (a := 9) (by decide) (by decide) (by omega)
  have h2 : BitVec.ofNat 64 (9 + l * 2 ^ 4) <<< 8 = BitVec.ofNat 64 ((9 + l * 2 ^ 4) * 2 ^ 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2, bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  unfold packHdr0
  congr 1
  simp only [TAG_CIRCUIT, KIND_WOTS_LEAF, KIND_REP, Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
  omega

/-- Bits 64 to 127 of a node with 120 or 119 low bits. -/
theorem lo1_120 (a : BitVec 256) (r : Nat) (hr : r < 131) :
    (nodeLo1 (BitVec.ofNat 129 ((a.extractLsb' 0 120).toNat + r * 2 ^ 120))).toNat = a.toNat / 2 ^ 64 % 2 ^ 56 + r * 2 ^ 56 := by
  have ha : (a.extractLsb' 0 120).toNat = a.toNat % 2 ^ 120 := by simp [BitVec.extractLsb'_toNat]
  rw [nodeLo1, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, ha, Nat.shiftRight_eq_div_pow]
  omega
theorem lo1_119 (a : BitVec 256) (r : Nat) (hr : r < 131) :
    (nodeLo1 (BitVec.ofNat 129 ((a.extractLsb' 0 119).toNat + r * 2 ^ 119))).toNat = a.toNat / 2 ^ 64 % 2 ^ 55 + r * 2 ^ 55 := by
  have ha : (a.extractLsb' 0 119).toNat = a.toNat % 2 ^ 119 := by simp [BitVec.extractLsb'_toNat]
  rw [nodeLo1, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, ha, Nat.shiftRight_eq_div_pow]
  omega
theorem lo0_eq (a : BitVec 256) (k r : Nat) (hk : 64 ≤ k) (hk' : k ≤ 120) (hr : r < 131) :
    (nodeLo0 (BitVec.ofNat 129 ((a.extractLsb' 0 k).toNat + r * 2 ^ k))).toNat = a.toNat % 2 ^ 64 := by
  have ha : (a.extractLsb' 0 k).toNat = a.toNat % 2 ^ k := by simp [BitVec.extractLsb'_toNat]
  obtain ⟨j, rfl⟩ : ∃ j, k = 64 + j := ⟨k - 64, by omega⟩
  have hj : 2 ^ (64 + j) = 2 ^ 64 * 2 ^ j := pow_add _ _ _
  have hj2 : 2 ^ j ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : a.toNat % 2 ^ (64 + j) + r * 2 ^ (64 + j) < 2 ^ 129 := by
    have h1 := Nat.mod_lt a.toNat (show 0 < 2 ^ (64 + j) by positivity)
    have h2 : (r + 1) * 2 ^ (64 + j) ≤ 131 * (2 ^ 64 * 2 ^ 56) := by rw [hj]; exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hj2)
    rw [Nat.succ_mul] at h2
    have : 131 * (2 ^ 64 * 2 ^ 56) < 2 ^ 129 := by decide
    omega
  rw [nodeLo0, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, ha, Nat.shiftRight_zero, Nat.mod_eq_of_lt hlt, hj, Nat.add_mod,
    show r * (2 ^ 64 * 2 ^ j) = 2 ^ 64 * (r * 2 ^ j) by ring, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod,
    Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)]

/-- The stub's fix of the middle word: bit 119 and up hold the high part. -/
theorem fix_lo1 (x : Word) (e q : Nat) (hq : q < 131) (hx : x.toNat = e % 2 ^ 56 + q * 2 ^ 56) :
    (((x <<< 9) >>> 9) ||| ((x >>> 56) <<< 55)).toNat = e % 2 ^ 55 + q * 2 ^ 55 := by
  have h1 : (x >>> 56).toNat = q := by rw [BitVec.toNat_ushiftRight, hx, Nat.shiftRight_eq_div_pow]; omega
  have h2 : ((x >>> 56) <<< 55).toNat = q <<< 55 := by
    rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_or, bv_shl_shr_toNat _ 9 (by decide), h2, show (64 - 9 : Nat) = 55 from rfl,
    nat_lor_eq_add_of_shift (Nat.mod_lt _ (by decide)), hx]
  omega

/-- The leaf node of a doubled layer, word by word from the node of `hout_nodem`. -/
theorem leaf_words {l : Nat} (hd : DBL l = true) (a : BitVec 256) :
    nodeLo0 (leafNodeOf l a) = nodeLo0 (merkleNodeOf a) ∧
    nodeLo1 (leafNodeOf l a) = ((nodeLo1 (merkleNodeOf a) <<< 9) >>> 9) ||| ((nodeLo1 (merkleNodeOf a) >>> 56) <<< 55) ∧
    nodeHiBit (leafNodeOf l a) = nodeHiBit (merkleNodeOf a) := by
  have hq : (a.extractLsb' 128 64).toNat % HI_A < 131 := Nat.mod_lt _ (by decide)
  have eL : leafNodeOf l a = BitVec.ofNat 129 ((a.extractLsb' 0 119).toNat + ((a.extractLsb' 128 64).toNat % HI_A) * 2 ^ 119) := by
    simp [leafNodeOf, hd]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [eL, merkleNodeOf, lo0_eq a 119 _ (by decide) (by decide) hq, lo0_eq a 120 _ (by decide) (by decide) hq]
  · apply BitVec.eq_of_toNat_eq
    rw [fix_lo1 _ (a.toNat / 2 ^ 64) _ hq (by rw [merkleNodeOf]; exact lo1_120 a _ hq), eL, lo1_119 a _ hq]
  · rw [merkle_hiBit_zero (inLeaf_leafNodeOf l a).inMerkle, merkle_hiBit_zero (inMerkle_merkleNodeOf a)]

#print axioms leaf_words
#print axioms houtNodeM_spec

end Alias29.Images.FieldTree
