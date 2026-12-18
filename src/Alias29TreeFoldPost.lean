import Alias29TreeFold
/- Adapted from 2756 Match/Machine/TreeLeafField and S2795/Machine helpers. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
theorem getD_elem {α : Type} (xs : List α) (d : α) {i : Nat} (hi : i < xs.length) :
    xs.getD i d = xs[i] := by simp [List.getD_eq_getElem?_getD,hi]
theorem getD_default {α : Type} (xs : List α) (d : α) {i : Nat} (hi : xs.length ≤ i) :
    xs.getD i d = d := by simp [List.getD_eq_getElem?_getD,hi]
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pk (hashBufRange writeHash_getMem_ne writeHash_getMem_words writeHash_regsPreserved)
/-! ### The pair blocks -/

/-- One pair block. -/
def PB (s : MachineState) (tree : Nat) (es : List Node) (p : Nat) : Prop :=
  s.getMem (BitVec.ofNat 64 (pairA p)) = BitVec.ofNat 64 ((nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2) * 2 ^ 41) ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 16)) = BitVec.ofNat 64 tree ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 40)) = nodeLo0 (pairOf es p).1 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 48)) = nodeLo1 (pairOf es p).1 ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 56)) = nodeLo0 (pairOf es p).2 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 64)) = nodeLo1 (pairOf es p).2

theorem PB.frame {s t : MachineState} {tree : Nat} {es : List Node} {p : Nat} (h : PB s tree es p)
    (hm : ∀ d, d = 0 ∨ d = 16 ∨ d = 40 ∨ d = 48 ∨ d = 56 ∨ d = 64 → t.getMem (BitVec.ofNat 64 (pairA p + d)) = s.getMem (BitVec.ofNat 64 (pairA p + d))) : PB t tree es p := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact ⟨(hm 0 (by omega)).trans h0, (hm 16 (by omega)).trans h1, (hm 40 (by omega)).trans h2, (hm 48 (by omega)).trans h3, (hm 56 (by omega)).trans h4, (hm 64 (by omega)).trans h5⟩

theorem hiMask_bit (es : List Node) (i : Nat) : hiMaskOf es / 2 ^ i % 2 = nodeHiBit (es.getD i 0) := by
  by_cases h : i < es.length
  · rw [hiMaskOf_bit es h, getD_elem _ _ h]
  · rw [getD_default _ _ (by omega), Nat.div_eq_of_lt (lt_of_lt_of_le (hiMaskOf_lt_pow es) (Nat.pow_le_pow_right (by decide) (by omega)))]
    decide

theorem hiMask_pair (es : List Node) (p : Nat) : hiMaskOf es / 4 ^ p % 4 = nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2 := by
  have h0 := hiMask_bit es (2 * p)
  have h1 := hiMask_bit es (2 * p + 1)
  rw [pow_succ, ← Nat.div_div_eq_div_mul] at h1
  rw [show (4 : Nat) ^ p = 2 ^ (2 * p) by rw [pow_mul]; norm_num]
  simp only [pairOf]; omega

theorem pair_bits {m : Nat} (hm : m < 2 ^ 64) : ((BitVec.ofNat 64 m &&& 3#64) <<< 41 : Word) = BitVec.ofNat 64 (m % 4 * 2 ^ 41) := by
  apply BitVec.eq_of_toNat_eq
  have e : (BitVec.ofNat 64 m &&& 3#64).toNat = m % 4 := by
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hm]; exact Nat.and_two_pow_sub_one_eq_mod m 2
  rw [BitVec.toNat_shiftLeft, e, Nat.shiftLeft_eq, BitVec.toNat_ofNat]

theorem pair_step {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) (tree : Nat) (es : List Node) (hes : es.length < 64) (p k : Nat) (hp : p < 10) (hk : k < 10) (s : MachineState)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 11)) (h7 : s.getReg .x7 = BitVec.ofNat 64 (pairA p)) (h28 : s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * p))
    (h29 : s.getReg .x29 = BitVec.ofNat 64 (k + 1)) (h30 : s.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ p)) (h14 : s.getReg .x14 = BitVec.ofNat 64 tree)
    (hm : ∀ i, i = 2 * p ∨ i = 2 * p + 1 → s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)) :
    ∃ t, Steps image s 17 17 t ∧ PB t tree es p ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(pairA p, pairA p + 72)] s t ∧
      t.getReg .x7 = BitVec.ofNat 64 (pairA (p + 1)) ∧ t.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * (p + 1)) ∧ t.getReg .x29 = BitVec.ofNat 64 k ∧
      t.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ (p + 1)) ∧ t.pc = b + BitVec.ofNat 64 (4 * if k = 0 then 28 else 11) := by
  have hH : hiMaskOf es / 4 ^ p < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le (hiMaskOf_lt_pow es) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hst := symRun_reloc rfPairS (by rfl) (show CodeAt image _ rfPair by simpa [rfPair] using CodeAt.sub hc 11 17 (by decide)) s hpc (by
    simp only [Result.obligs, rfPairS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h7, h28, pairA]
    interval_cases p <;> decide)
  have hdec : BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k := bv_add_neg_one (by omega)
  have m0 := hm (2 * p) (by omega)
  have m1 := hm (2 * p + 1) (by omega)
  refine ⟨_, hst, ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb := hiMask_pair es p
    have e0 := pair_bits hH
    rw [hb] at e0
    simp only [PB, pairOf] at e0 ⊢
    generalize es.getD (2 * p) 0 = A at *
    generalize es.getD (2 * p + 1) 0 = B at *
    generalize hiMaskOf es / 4 ^ p = H at *
    simp only [SymState.toState_getMem, rfPairS.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28, h30, h14]
    interval_cases p <;> simp [pairA] at m0 m1 e0 ⊢ <;> simp_all
  · apply Pk.SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [rfPairS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    simp only [pairA] at h0 h7
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rintro rfl; simp only [Addr.eval, E.eval, h7, BitVec.toNat_add, BitVec.toNat_ofNat] at h0; omega)
  · simp only [SymState.toState_getReg, rfPairS.res, RegFile.get, E.eval, BinOp.eval, h7, pairA]; interval_cases p <;> rfl
  · simp only [SymState.toState_getReg, rfPairS.res, RegFile.get, E.eval, BinOp.eval, h28]; interval_cases p <;> rfl
  · simp only [SymState.toState_getReg, rfPairS.res, RegFile.get, E.eval, BinOp.eval, h29]; exact hdec
  · simp only [SymState.toState_getReg, rfPairS.res, RegFile.get, E.eval, BinOp.eval, h30]
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 64 _) >>> 2).toNat = _
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hH, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_succ,
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (Nat.le_succ p)) (by positivity)) hH)]
  · simp only [SymState.toState_pc, rfPairS.res, E.eval, BinOp.eval, h29, hdec, CmpOp.eval]
    interval_cases k <;> exact bv_reloc_off b _ _ _ rfl

theorem pair_loop {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) (tree M : Nat) (es : List Node) (hes : es.length < 64) (hM : M ≤ 10) :
    ∀ (k p : Nat) (s : MachineState), p + (k + 1) = M → s.pc = b + BitVec.ofNat 64 (4 * 11) → s.getReg .x7 = BitVec.ofNat 64 (pairA p) → s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * p) →
      s.getReg .x29 = BitVec.ofNat 64 (k + 1) → s.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ p) → s.getReg .x14 = BitVec.ofNat 64 tree →
      (∀ i < 2 * M, s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)) →
      ∃ t, Steps image s (17 * (k + 1)) (17 * (k + 1)) t ∧ (∀ q, p ≤ q → q < M → PB t tree es q) ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(pairA p, 0x38d0)] s t ∧
        t.pc = b + BitVec.ofNat 64 (4 * 28) := by
  intro k
  induction k with
  | zero =>
    intro p s hp hpc h7 h28 h29 h30 h14 hm
    obtain ⟨t, hst, hpb, hr, hme, -, -, -, -, hpt⟩ := pair_step hc tree es hes p 0 (by omega) (by omega) s hpc h7 h28 h29 h30 h14 (fun i hi => hm i (by omega))
    refine ⟨t, hst, fun q h1 h2 => by obtain rfl : q = p := by omega
                                      exact hpb, hr, hme.mono ?_, hpt⟩
    intro a ha rng hrng
    have h0 := ha _ (List.mem_singleton.2 rfl)
    rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA] at h0 ⊢; omega
  | succ k ih =>
    intro p s hp hpc h7 h28 h29 h30 h14 hm
    obtain ⟨u, hst, hpb, hr, hme, g7, g28, g29, g30, hpu⟩ := pair_step hc tree es hes p (k + 1) (by omega) (by omega) s hpc h7 h28 h29 h30 h14 (fun i hi => hm i (by omega))
    rw [if_neg (by omega)] at hpu
    have hlow : ∀ i < 2 * M, ∀ d, d = 0x1610 ∨ d = 0x1618 → u.getMem (BitVec.ofNat 64 (d + 16 * i)) = s.getMem (BitVec.ofNat 64 (d + 16 * i)) := fun i hi d hd =>
      hme _ (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [pairA]; omega)
    obtain ⟨t, hst', hpb', hr', hme', hpt⟩ := ih (p + 1) u (by omega) hpu g7 g28 g29 g30 (by rw [hr .x14 (by decide), h14])
      (fun i hi => by rw [hlow i hi _ (Or.inl rfl), hlow i hi _ (Or.inr rfl)]; exact hm i hi)
    refine ⟨t, Steps.of_eq (hst.trans hst') (by ring) (by ring), fun q h1 h2 => ?_, hr.trans hr' (by decide) (by decide), ?_, hpt⟩
    · by_cases h : q = p
      · subst h
        exact hpb.frame fun d hd => hme' _ (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      · exact hpb' q (by omega) h2
    · refine (hme.mono ?_).trans (hme'.mono ?_) <;>
        (intro a ha rng hrng
         have h0 := ha _ (List.mem_singleton.2 rfl)
         rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA] at h0 ⊢; omega)

/-! ### The steps of an absorbing chain -/

theorem fold_node (ans : BitVec 256) :
    nodeLo0 (chainNodeOf ans) = ans.extractLsb' 0 64 ∧
    nodeLo1 (chainNodeOf ans) = (((ans.extractLsb' 64 64) <<< 7) >>> 7) ||| (rv64_remu (ans.extractLsb' 128 64) 131#64 <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) = rv64_remu (ans.extractLsb' 128 64) 131#64 >>> 7 :=
  node_c1_parts ans HI_A (by decide) (by decide)

theorem fold_bits (a b c : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    (BitVec.ofNat 64 ((b + 2 * c) * 2 ^ 41) ||| (BitVec.ofNat 64 a <<< 40) : Word) = BitVec.ofNat 64 (a + 2 * b + 4 * c) <<< 40 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

/-- Header of a step: the stored top bits of the pair, the top bit of the node, and the fixed part. -/
theorem fold_hdr (K l lf c st : Nat) (x y z : Node) :
    ((BitVec.ofNat 64 ((nodeHiBit y + 2 * nodeHiBit z) * 2 ^ 41) ||| (BitVec.ofNat 64 (nodeHiBit x) <<< 40)) ||| packHdr0 0 K l lf c st 0 : Word) = packHdr0 0 K l lf c st (hiMaskOf [x, y, z]) := by
  have hm : hiMaskOf [x, y, z] = nodeHiBit x + 2 * nodeHiBit y + 4 * nodeHiBit z := by simp [hiMaskOf]; ring
  have hx := nodeHiBit_lt2 x
  have hy := nodeHiBit_lt2 y
  have hz := nodeHiBit_lt2 z
  rw [hm, fold_bits _ _ _ hx hy hz, BitVec.or_comm]
  exact packHdr0_or_hiMask K l lf c st _ (by omega)

/-- Registers and pair blocks at the head of the loop, `n` steps before the end. -/
structure LoopSt (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node) : Prop where
  h5 : s.getReg .x5 = 0#64
  h7 : s.getReg .x7 = 1#64 <<< 33
  h10 : 0 < n → s.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8)
  h11 : s.getReg .x11 = 64#64
  h12 : s.getReg .x12 = ADDR_HOUT
  h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0
  h14 : s.getReg .x14 = 131#64
  h15 : s.getReg .x15 = BitVec.ofNat 64 (72 * foldM l)
  h16 : s.getReg .x16 = BitVec.ofNat 64 n
  h17 : s.getReg .x17 = 13832#64
  node : NodeRegs s .x28 .x29 .x30 x
  blk : ∀ p < foldM l, PB s tree es p

/-- Registers that the loop changes. -/
def lpClob : List Reg := [.x6, .x10, .x13, .x16, .x28, .x29, .x30, .x31]
/-- Memory that a chain changes. -/
abbrev foldRng : List (Nat × Nat) := [(0x1000, 0x1060), (0x3600, 0x38d0)]

theorem ix_next {l c st : Nat} (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (h : st + 1 ≤ htW l - 2) :
    (foldIx l c st = 0 → foldIx l c (st + 1) = foldM l - 1) ∧ (foldIx l c st ≠ 0 → foldIx l c (st + 1) = foldIx l c st - 1) := by
  unfold foldIx
  rcases foNat l hl with ⟨hL, hA, h1, h2, -⟩ | ⟨hL, hA, h1, h2, -⟩ <;> (rw [hL] at hcL; rw [hA] at hcA ⊢; rw [h2] at h ⊢; rw [h1]; interval_cases c <;> omega)

/-- After the hash call: next node, next header, next pair block. -/
theorem fold_post {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) (l tree lf c st n : Nat) (es : List Node) (ans : BitVec 256) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st + (n + 1) ≤ htW l - 1)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 60)) (h5 : s.getReg .x5 = 0#64) (h7 : s.getReg .x7 = 1#64 <<< 33) (h10 : s.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8))
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = ADDR_HOUT) (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0) (h14 : s.getReg .x14 = 131#64)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 (72 * foldM l)) (h16 : s.getReg .x16 = BitVec.ofNat 64 (n + 1)) (h17 : s.getReg .x17 = 13832#64)
    (hw0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64) (hw1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64) (hw2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hblk : ∀ p < foldM l, PB s tree es p) :
    ∃ t k cy, k ≤ 15 ∧ cy ≤ 18 ∧ Steps image s k cy t ∧ LoopSt t l tree lf c (st + 1) n (chainNodeOf ans) es ∧ t.pc = b + BitVec.ofNat 64 (4 * if n = 0 then 75 else 52) ∧
      RegsPreserved lpClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hN := foNat l hl
  have hp8 : foldIx l c st < foldM l := Nat.mod_lt _ (by omega)
  have hst1 := symRun_reloc rfPostS (by rfl) (show CodeAt image _ rfPost by simpa [rfPost] using CodeAt.sub hc 60 12 (by decide)) s hpc (by
    simp only [Result.obligs, rfPostS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12, ADDR_HOUT]; decide)
  set u := rfPostS.res.st.toState s (rfPostS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 60)) - 0x1000#64)) with hu
  have hur : RegsPreserved [.x6, .x13, .x16, .x28, .x29, .x30] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u13 : u.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st + 1) 0 := by
    simp only [hu, SymState.toState_getReg, rfPostS.res, RegFile.get, E.eval, BinOp.eval, h13, h7]
    exact packHdr0_add_step KIND_F_HT l lf c st (by omega)
  have u16 : u.getReg .x16 = BitVec.ofNat 64 n := by
    simp only [hu, SymState.toState_getReg, rfPostS.res, RegFile.get, E.eval, BinOp.eval, h16]
    exact bv_add_neg_one (by omega)
  have unode : NodeRegs u .x28 .x29 .x30 (chainNodeOf ans) := by
    obtain ⟨e0, e1, e2⟩ := fold_node ans
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hu, SymState.toState_getReg, rfPostS.res, RegFile.get, E.eval, BinOp.eval, h12, h14, hw0, hw1, hw2]
    · exact e0.symm
    · exact e1.symm
    · exact e2.symm
  -- the pointer before the last two instructions
  have hmid : ∃ v k, k ≤ 1 ∧ Steps image u k k v ∧ v.pc = b + BitVec.ofNat 64 (4 * 73) ∧ RegsPreserved [.x10] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧
      v.getReg .x10 = BitVec.ofNat 64 (pairA (if foldIx l c st = 0 then foldM l else foldIx l c st) + 8) := by
    by_cases h0 : foldIx l c st = 0
    · have hupc : u.pc = b + BitVec.ofNat 64 (4 * 72) := by
        simp only [hu, SymState.toState_pc, rfPostS.res, E.eval, h10, h17, h0, CmpOp.eval]; exact bv_reloc_off b _ _ _ rfl
      have hst2 := symRun_reloc rfAddS (by rfl) (show CodeAt image _ rfAdd by simpa [rfAdd] using CodeAt.sub hc 72 1 (by decide)) u hupc (by simp [Result.obligs, rfAddS.res, Oblig.all])
      refine ⟨_, 1, le_rfl, hst2, ?_, SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _, ?_⟩
      · simp only [SymState.toState_pc, rfAddS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
      · simp only [SymState.toState_getReg, rfAddS.res, RegFile.get, E.eval, BinOp.eval, hur .x10 (by decide), hur .x15 (by decide), h10, h15, h0, if_true, ← BitVec.ofNat_add, pairA]
        congr 1; ring
    · refine ⟨u, 0, by omega, Steps.refl u, ?_, RegsPreserved.refl _ _, fun _ => rfl, ?_⟩
      · have hne : BitVec.ofNat 64 (pairA (foldIx l c st) + 8) ≠ 13832#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)] at this; simp only [pairA] at this
          have e : (13832#64).toNat = 13832 := rfl
          omega
        simp only [hu, SymState.toState_pc, rfPostS.res, E.eval, h10, h17, CmpOp.eval, bne_iff_ne, if_pos hne]; exact bv_reloc_off b _ _ _ rfl
      · rw [hur .x10 (by decide), h10, if_neg h0]
  obtain ⟨v, k, hk, hstv, hvpc, hvr, hvm, v10⟩ := hmid
  have hst3 := symRun_reloc rfEndS (by rfl) (show CodeAt image _ rfEnd by simpa [rfEnd] using CodeAt.sub hc 73 2 (by decide)) v hvpc (by simp [Result.obligs, rfEndS.res, Oblig.all])
  set t := rfEndS.res.st.toState v (rfEndS.res.pc.eval v + ((b + BitVec.ofNat 64 (4 * 73)) - 0x1000#64)) with ht
  have htr : RegsPreserved [.x10] v t := SymState.regsPreserved rfl v _
  have htm : ∀ a, t.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have hut : RegsPreserved [.x10] u t := hvr.trans htr (fun _ h => h) (fun _ h => h)
  have hall : RegsPreserved lpClob s t := hur.trans hut (by decide) (by decide)
  have hmem : ∀ a, t.getMem a = s.getMem a := fun a => by rw [htm, hvm, hum]
  refine ⟨t, 12 + k + 2, 15 + k + 2, by omega, by omega, (hst1.trans hstv).trans hst3, ⟨?_, ?_, fun hn => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hall, hmem⟩
  · rw [hall .x5 (by decide), h5]
  · rw [hall .x7 (by decide), h7]
  · simp only [ht, SymState.toState_getReg, rfEndS.res, RegFile.get, E.eval, BinOp.eval, v10]
    have hx := ix_next hl hcA hcL (show st + 1 ≤ htW l - 2 by omega)
    have e : ∀ q q' : Nat, q < 11 → q' + 1 = q → (BitVec.ofNat 64 (pairA q + 8) + 18446744073709551544#64 : Word) = BitVec.ofNat 64 (pairA q' + 8) := by
      intro q q' hq hq'; subst hq'
      have : q' < 10 := by omega
      interval_cases q' <;> decide
    by_cases h0 : foldIx l c st = 0
    · rw [if_pos h0, hx.1 h0]; exact e _ _ (by omega) (by omega)
    · rw [if_neg h0, hx.2 h0]; exact e _ _ (by omega) (by omega)
  · rw [hall .x11 (by decide), h11]
  · rw [hall .x12 (by decide), h12]
  · rw [hut .x13 (by decide), u13]
  · rw [hall .x14 (by decide), h14]
  · rw [hall .x15 (by decide), h15]
  · rw [hut .x16 (by decide), u16]
  · rw [hall .x17 (by decide), h17]
  · exact ⟨by rw [hut .x28 (by decide)]; exact unode.1, by rw [hut .x29 (by decide)]; exact unode.2.1, by rw [hut .x30 (by decide)]; exact unode.2.2⟩
  · exact fun p hp => (hblk p hp).frame fun d _ => hmem _
  · simp only [ht, SymState.toState_pc, rfEndS.res, E.eval, hvr .x16 (by decide), u16, CmpOp.eval]
    by_cases h0 : n = 0
    · subst h0; exact bv_reloc_off b _ _ _ rfl
    · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
      simp only [bne_iff_ne, if_pos hne, if_neg h0]; exact bv_reloc_off b _ _ _ rfl


#print axioms fold_post

end Alias29.Images.FieldTree
