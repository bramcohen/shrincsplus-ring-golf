import Alias29TreeLeafFrame
import Alias29TreeLeafLoop
import Alias29TreeDoubleRun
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
/-- Leaf hash and exit, after all chains. -/
theorem leafTail_spec {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) (hD : DoubleAt image T) {F l tree lf sv : Nat} {cb : Word} (s : MachineState)
    (hl : l < 4) (hlf : lf < 4096) (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv : sv + 704 ≤ 0x3600)
    (hw : sv ≠ 0 → 0x2000 ≤ sv) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128)) (xs : List (Node × Node)) (t : MachineState)
    (I : LeafInv T F l tree lf sv cb s (htL l) xs t) :
    SimRun image t (hQuery (wireFoldLeaf l tree lf ((xs.drop (foldA l)).map Prod.fst)) >>= leafFinM l tree lf) 84 (fun u nd c =>
      u.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), saveR sv (htL l), (F - 32, F + 128)] s u ∧ NodeRegs u .x10 .x11 .x12 nd ∧
      InLeaf l nd ∧ (sv ≠ 0 → ∀ j < htL l, NodeAt u (BitVec.ofNat 64 (sv + 32 * j)) (xs.getD j 0).2) ∧ Cost c 100 (1 + dblN l)) := by
  obtain ⟨hL1, hL2, hW1, hW2, hA, _⟩ := htL_bd hl
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have hlen := I.len
  have hld : ((xs.drop (foldA l)).map Prod.fst).length = 3 := by rw [List.length_map, List.length_drop]; omega
  have hhm : hiMaskOf ((xs.drop (foldA l)).map Prod.fst) < 2 ^ 24 := lt_of_lt_of_le (hiMaskOf_lt_pow _) (Nat.pow_le_pow_right (by decide) (by omega))
  have h24 : t.getReg .x24 >>> (htL l - 3) = BitVec.ofNat 64 (hiMaskOf ((xs.drop (foldA l)).map Prod.fst)) := by
    have e := hiMaskOf_append ((xs.take (foldA l)).map Prod.fst) ((xs.drop (foldA l)).map Prod.fst)
    have hlt := hiMaskOf_lt_pow ((xs.take (foldA l)).map Prod.fst)
    have hall := hiMaskOf_lt_pow (xs.map Prod.fst)
    rw [← List.map_append, List.take_append_drop] at e
    rw [List.length_map, List.length_take, Nat.min_eq_left (by omega)] at e hlt
    rw [List.length_map] at hall
    have h64 : hiMaskOf (xs.map Prod.fst) < 2 ^ 64 := hall.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [I.hi, show htL l - 3 = foldA l by omega]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt (hhm.trans (by decide)), Nat.shiftRight_eq_div_pow, e,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add]
  obtain ⟨t1, a1, p1, r1, m1, x5, x10, x11, x12, g0, g8⟩ := lfQ_spec hT t (by rw [I.pc, if_neg (by omega)]) I.regs hl hlf _ hhm h24
  have hf : fetch image t1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hT.ht_leaf_s6 13 0x00000073#32 rfl t1 (by rw [p1, BitVec.add_assoc]; rfl), decode_ecall]
  have hv : hashArgumentsValid t1 = true := by
    rcases layer_cases hl with rfl | rfl | rfl | rfl <;> exact hashArgumentsValid_of t1 _ ADDR_HOUT 1 x10 x11 x12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput t1 = wireFoldLeaf l tree lf ((xs.drop (foldA l)).map Prod.fst) := by
    unfold wireFoldLeaf wireCircuit
    apply hashInput_eq_mkQuery t1 (BitVec.ofNat 64 (0x15d0 + 16 * htL l)) 1 (by decide) _ x10 x11 (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega)
    intro j hj
    rw [← BitVec.ofNat_add]
    by_cases hj0 : j = 0
    · subst hj0; exact g0
    by_cases hj1 : j = 1
    · subst hj1
      rw [show 0x15d0 + 16 * htL l + 8 * 1 = 0x15d8 + 16 * htL l by omega]; exact g8
    simp only [hj0, hj1, if_false]
    rw [m1 _ (by simp only [List.forall_mem_singleton]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega)]
    unfold nodesPayloadWord
    have hge : ((xs.drop (foldA l)).map Prod.fst)[(j - 2) / 2]? = some (xs.getD (foldA l + (j - 2) / 2) 0).1 := by
      rw [List.getElem?_map, List.getElem?_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [hge]
    dsimp only
    have e := I.ends (foldA l + (j - 2) / 2) (by omega)
    split_ifs with hp
    · rw [show 0x15d0 + 16 * htL l + 8 * j = 0x1610 + 16 * (foldA l + (j - 2) / 2) by omega]; exact e.1
    · rw [show 0x15d0 + 16 * htL l + 8 * j = 0x1618 + 16 * (foldA l + (j - 2) / 2) by omega]; exact e.2
  refine (Pk.simPre a1 (SimRun.bind_flat (SimRun.of_hash hf x5 hv hq) (m₂ := 61) (fun w ans c hw' _ => ?_)) (fun _ _ _ h => h)).conseq
    (by omega) (fun _ _ _ h _ => h)
  obtain ⟨rfl, rfl⟩ := hw'
  have hwo := writeHash_getMem_words t1 ans
  rw [x12] at hwo
  have m2 : MemEqOutside [(0x1040, 0x1060)] t1 (writeHash t1 ans) := fun a ha => by
    simp only [List.forall_mem_singleton] at ha
    apply writeHash_getMem_ne <;> rw [x12] <;> rintro rfl <;> revert ha <;> decide
  obtain ⟨t3, a3, p3, ra3, r3, m3⟩ := call_step hT.ht_leaf_c4 (writeHash t1 ans) (by rw [writeHash_pc, p1, BitVec.add_assoc]; rfl)
  have R3 : RegsPreserved (.x24 :: callerClob) t t3 :=
    (r1.trans (writeHash_regsPreserved [] t1 ans) (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
  have hAt : HoutAt t3 ans := fun i hi => by
    rw [m3]
    interval_cases i
    · simpa using hwo.1
    · exact hwo.2.1
    · exact hwo.2.2.1
    · exact hwo.2.2.2
  have q10 : t3.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) := (r3 .x10 (by decide)).trans ((writeHash_getReg _ _ _).trans x10)
  have D := dbl_spec hD t3 p3 hl hlf ((R3 _ (by decide)).trans I.regs.r8) ((R3 _ (by decide)).trans I.regs.r9) ((R3 _ (by decide)).trans I.regs.r18) q10
    (by omega) (by omega) (by omega) hAt
  refine (Pk.simPre a3 (D.then_steps_var (M := 12) ?_) (fun _ _ _ h => h)).conseq (by omega) (fun _ _ _ h _ => h)
  rintro t4 nd c4 ⟨p4, v4, i4, r4, m4, k4⟩ _
  have R4 : RegsPreserved (.x24 :: callerClob) t t4 := R3.trans r4 (fun _ h => h) (by decide)
  have M4 : MemEqOutside [(0x1000, 0x1060), (0x15d0 + 16 * htL l, 0x15d0 + 16 * htL l + 64)] t t4 := fun a ha => by
    have h1 := ha _ List.mem_cons_self
    have h2 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only at h1 h2
    rw [m4 a ha, m3, m2 a (by simp only [List.forall_mem_singleton]; omega), m1 a (by simp only [List.forall_mem_singleton]; omega)]
  have sv4 : FrameSaved leafSave F s t4 := I.saved.keep M4 (by decide) (by omega)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega) (by decide)
  obtain ⟨t5, a5, p5, r5, m5, v5, s5⟩ := lfX_spec hT t4 (by rw [p4, ra3, BitVec.add_assoc]; rfl) ((R4 _ (by decide)).trans I.regs.r2) hF8 hFhi
  have S5 : ∀ p ∈ leafSave, t5.getReg p.1 = s.getReg p.1 := fun p hp => (s5 p hp).trans (sv4 p hp)
  refine ⟨12, 12, t5, le_rfl, a5, ?_⟩
  refine ⟨?_, ?_, fun a ha => ?_, ⟨?_, ?_, ?_⟩, i4, fun h0 j hj => ?_, ?_⟩
  · rw [p5, S5 (.x1, 0) (by decide)]
  · have sub1 : ∀ r ∈ Reg.x2 :: leafSave.map Prod.fst, r ∈ leafAll := by decide
    have sub2 : ∀ r ∈ leafAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ leafSave.map Prod.fst := by decide
    have R5 : ∀ r, r ∉ leafAll → t5.getReg r = s.getReg r := fun r hr =>
      ((r5 r (fun h => hr (sub1 r h))).trans (R4 r (fun h => hr ((by decide : ∀ r ∈ Reg.x24 :: callerClob, r ∈ leafAll) r h)))).trans (I.keep r hr)
    intro r hr
    by_cases h2 : r = .x2
    · subst h2; exact v5.trans hsp.symm
    by_cases h3 : r ∈ leafSave.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h3
      exact S5 p hp
    · refine R5 r fun h => ?_
      rcases sub2 r h with h | h | h
      exacts [hr h, h2 h, h3 h]
  · have ha' := ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha'
    rw [m5, M4 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), I.mem a ha]
  · exact (r5 _ (by decide)).trans v4.1
  · exact (r5 _ (by decide)).trans v4.2.1
  · exact (r5 _ (by decide)).trans v4.2.2
  · have := hw h0
    refine (I.opened h0 j hj).of_memEqOutside (fun a ha => (m5 a).trans (M4 a ha)) ?_ ?_ ?_ <;>
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] <;> omega
  · have hd := dblN_le l
    unfold Cost at k4
    unfold Cost ExecCost.add
    simp only [wireFoldLeaf, wireCircuit, mkQuery_blocks, ORACLE_QUERY_RISCV_CYCLES] at k4 ⊢
    omega

#print axioms leafTail_spec

end Alias29.Images.FieldTree
