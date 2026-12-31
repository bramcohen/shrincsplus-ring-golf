import Alias29TreeFoldPost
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
abbrev L_MAX : Nat := 22
abbrev KIND_WOTS_LEAF : Nat := 1
abbrev ADDR_WOTS_DIGS := 0x1260#64
def CODE_ht_leaf := unpack 32 109 Sections.CODE_ht_leaf
def CODE_ht_leaf_s1 := (CODE_ht_leaf.drop 34).take 18
def CODE_ht_leaf_s2 := (CODE_ht_leaf.drop 53).take 10
def CODE_ht_leaf_s3 := (CODE_ht_leaf.drop 64).take 5
def leafC4 := (CODE_ht_leaf.drop 70).take 11
def leafC5 := (CODE_ht_leaf.drop 82).take 14
def CODE_ht_leaf_s5 := (CODE_ht_leaf.drop 97).take 12
def WDigs (s : MachineState) (ds : List Nat) (n : Nat) : Prop := ∀ c < n, s.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)) = BitVec.ofNat 64 (ds.getD c 0)
def CallAt (image : Image) (pc target : BitVec 64) : Prop :=
  ∃ w off, CodeAt image pc [w] ∧ decodeInstruction w = some (.base (.JAL .x1 off)) ∧ pc + RiscvZkvm.Rv64.signExtend21 off = target
structure FieldAt (image : Image) (b : BitVec 64) : Prop where
  mulmod : CodeAt image b mulmodC
  coefs : CodeAt image (b + FIELD_coefs) coefsC
  poly_at : CodeAt image (b + FIELD_poly_at) polyAtC

/-- Entry points used by the tree routines. -/
structure TreeEnt where
  run_chain : BitVec 64
  run_fold : BitVec 64
  fold_buf : BitVec 64
  hout_nodem : BitVec 64
  field : BitVec 64
  leaf_pos : BitVec 64
  ht_leaf : BitVec 64
  ht_tree : BitVec 64
  ms_search : BitVec 64
  dbl : BitVec 64

/-- What `ht_leaf` uses of the new routines (lane R proves it from their code). -/
structure FoldRuns (image : Image) (E : TreeEnt) : Prop where
  low : RunFoldLow image E.run_fold
  high : RunFoldHigh image E.run_fold
  buf : FoldBuf image E.fold_buf

/-- A `jal zero` at `pc` that goes to `target`. -/
def LeafJmpAt (image : Image) (pc target : BitVec 64) : Prop :=
  ∃ w off, CodeAt image pc [w] ∧ decodeInstruction w = some (.base (.JAL .x0 off)) ∧ pc + RiscvZkvm.Rv64.signExtend21 off = target
structure TreeLayout (image : Image) (E : TreeEnt) (fullChain : BitVec 64) : Prop where
  run_chain : CodeAt image E.run_chain CODE_run_chain
  fold : FoldRuns image E
  field : FieldAt image E.field
  ht_leaf_s0 : CodeAt image (E.ht_leaf + 0x0#64) (CODE_ht_leaf.take 33)
  ht_leaf_c0 : CallAt image (E.ht_leaf + 0x84#64) (E.field + FIELD_poly_at)  -- poly_at
  ht_leaf_s1 : CodeAt image (E.ht_leaf + 0x88#64) CODE_ht_leaf_s1
  ht_leaf_c1 : CallAt image (E.ht_leaf + 0xd0#64) E.run_fold
  ht_leaf_s2 : CodeAt image (E.ht_leaf + 0xd4#64) CODE_ht_leaf_s2
  ht_leaf_c2 : CallAt image (E.ht_leaf + 0xfc#64) E.run_fold
  ht_leaf_s3 : CodeAt image (E.ht_leaf + 0x100#64) CODE_ht_leaf_s3
  ht_leaf_c3 : CallAt image (E.ht_leaf + 0x114#64) fullChain
  ht_leaf_s4 : CodeAt image (E.ht_leaf + 0x118#64) leafC4
  ht_leaf_c5 : CallAt image (E.ht_leaf + 0x144#64) E.fold_buf
  ht_leaf_s6 : CodeAt image (E.ht_leaf + 0x148#64) leafC5
  ht_leaf_c4 : CallAt image (E.ht_leaf + 0x180#64) E.dbl  -- the leaf stub
  ht_leaf_s5 : CodeAt image (E.ht_leaf + 0x184#64) CODE_ht_leaf_s5
theorem call_step {image : Image} {pc target : Word} (h : CallAt image pc target) (s : MachineState) (hpc : s.pc = pc) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = target ∧ t.getReg .x1 &&& ~~~1#64 = pc + 4#64 ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨w, off, hc, hd, ht⟩ := h
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hc 0 w rfl s (by rw [hpc]; exact (BitVec.add_zero pc).symm), hd]
  refine ⟨_, Steps.of_jal_ra hf, by change s.pc + signExtend21 off = target; rw [hpc, ht], ?_, ?_, fun a => jal_getMem _ _ _ _⟩
  · rw [jal_getReg_x1, hpc]
    exact ret_align hc.2.1 1
  · intro r hr
    exact jal_getReg_ne _ _ _ (by simpa using hr)

theorem piece {image : Image} {b off off' : Word} {code : List (BitVec 32)} (h : CodeAt image (b + off) code) (idx len : Nat)
    (hlen : idx + len ≤ code.length) (ho : off + BitVec.ofNat 64 (4 * idx) = off') : CodeAt image (b + off') ((code.drop idx).take len) := by
  have := CodeAt.sub h idx len hlen
  rwa [BitVec.add_assoc, ho] at this

/-! ### Memory outside some ranges -/

/-- Split `∀ rng ∈ [..], ..` and let `omega` finish. -/
macro "mout" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, BitVec.toNat_add, BitVec.toNat_ofNat] at *
  omega))

theorem memOut_trans {r₁ r₂ r : List (Nat × Nat)} {s t u : MachineState} (h₁ : MemEqOutside r₁ s t) (h₂ : MemEqOutside r₂ t u)
    (e₁ : ∀ a : Word, (∀ rng ∈ r, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → ∀ rng ∈ r₁, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat)
    (e₂ : ∀ a : Word, (∀ rng ∈ r, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → ∀ rng ∈ r₂, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) : MemEqOutside r s u :=
  MemEqOutside.trans (h₁.mono e₁) (h₂.mono e₂)
theorem NodeAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {addr : Word} {nd : Node}
    (hm : MemEqOutside ranges s t) (hn : NodeAt s addr nd)
    (h0 : ∀ r ∈ ranges, addr.toNat < r.1 ∨ r.2 ≤ addr.toNat)
    (h8 : ∀ r ∈ ranges, (addr + 8#64).toNat < r.1 ∨ r.2 ≤ (addr + 8#64).toNat)
    (h16 : ∀ r ∈ ranges, (addr + 16#64).toNat < r.1 ∨ r.2 ≤ (addr + 16#64).toNat) :
    NodeAt t addr nd :=
  ⟨(hm addr h0).trans hn.1, (hm (addr + 8#64) h8).trans hn.2.1, (hm (addr + 16#64) h16).trans hn.2.2⟩
theorem hiMaskOf_append_singleton (xs : List Node) (nd : Node) :
    hiMaskOf (xs ++ [nd]) = hiMaskOf xs + nodeHiBit nd * 2 ^ xs.length := by
  unfold hiMaskOf
  rw [List.zipIdx_append, List.foldl_append]
  simp

theorem hiMaskOf_or_append (xs : List Node) (nd : Node) (hlen : xs.length < 24) :
    BitVec.ofNat 64 (hiMaskOf xs) ||| (BitVec.ofNat 64 (nodeHiBit nd) <<< xs.length) =
      BitVec.ofNat 64 (hiMaskOf (xs ++ [nd])) := by
  rw [hiMaskOf_append_singleton]
  have hlt1 : hiMaskOf xs < 2 ^ xs.length := hiMaskOf_lt_pow xs
  have hlt2 : nodeHiBit nd * 2 ^ xs.length < 2 ^ 64 := by
    have hb : nodeHiBit nd < 2 := nodeHiBit_lt2 nd
    have h1 : nodeHiBit nd * 2 ^ xs.length < 2 * 2 ^ xs.length :=
      Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by decide))
    have h2 : 2 * 2 ^ xs.length ≤ 2 ^ 64 := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le h1 h2
  exact bv_or_shift_eq_add hlt1 (by omega) hlt2
theorem packHdr0_fHt (layer lf ch : Nat) (hly : layer < 16) (hlf : lf < 4096) (hc : ch < 32) :
    ((BitVec.ofNat 64 layer <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) |||
      (BitVec.ofNat 64 ch <<< 28) = packHdr0 0 KIND_F_HT layer lf ch 0 0 := by
  have h := packHdr0_or_fields 0 KIND_F_HT layer lf ch 0 (by decide) (by decide) hly hlf hc (by decide)
  simpa [KIND_F_HT] using h

theorem packHdr0_wotsLeaf (layer lf hiMask : Nat) (hly : layer < 16) (hlf : lf < 4096) (hhi : hiMask < 2 ^ 24) :
    (((256#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 lf <<< 16)) |||
      (BitVec.ofNat 64 hiMask <<< 40)) = packHdr0 0 KIND_WOTS_LEAF layer lf 0 0 hiMask := by
  have h := packHdr0_or_fields 0 KIND_WOTS_LEAF layer lf 0 hiMask (by decide) (by decide) hly hlf (by decide) hhi
  simpa [KIND_WOTS_LEAF, show (1#64 <<< 8 : Word) = 256#64 from rfl] using h
theorem wdigs_keep {rs : List (Nat × Nat)} {s t : MachineState} {ds : List Nat} {n : Nat} (hm : MemEqOutside rs s t) (h : WDigs s ds n)
    (hn : n ≤ 22) (ho : ∀ rng ∈ rs, 0x1310 ≤ rng.1 ∨ rng.2 ≤ 0x1260) : WDigs t ds n := fun c hc =>
  (hm _ fun rng hr => by have := ho rng hr; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega).trans (h c hc)

/-! ### Shape of the layers -/

theorem layer_cases {l : Nat} (hl : l < 4) : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
theorem coef_keep {rs : List (Nat × Nat)} {s t : MachineState} {b : Word} {cs : List Nat} (hm : MemEqOutside rs s t) (h : CoefAt s b cs)
    (hb : CBuf b) (ho : ∀ rng ∈ rs, b.toNat + 808 ≤ rng.1 ∨ rng.2 ≤ b.toNat) : CoefAt t b cs := by
  have hb' : b.toNat = 0x5c00 ∨ b.toNat = 0x6000 ∨ b.toNat = 0x6400 := by rcases hb with rfl | rfl | rfl <;> decide
  have hl := h.len
  refine ⟨h.pos, h.len, h.lt, fun i hi => ?_, (hm _ fun rng hr => ?_).trans h.last⟩
  · refine (h.mem i hi).of_memEqOutside hm ?_ ?_ ?_ <;> intro rng hr <;> have := ho rng hr <;>
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  · have := ho rng hr; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ### Shape of the layers -/

theorem htL_bd {l : Nat} (hl : l < 4) : 21 ≤ htL l ∧ htL l ≤ 22 ∧ 43 ≤ htW l ∧ htW l ≤ 55 ∧ foldA l + 3 = htL l ∧ 2 * foldM l = foldA l + htL l % 21 := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide

theorem htN_bd {l : Nat} (hl : l < 4) : htN l ≤ 992 := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide

theorem merkle_lt (ans : BitVec 256) : (merkleNodeOf ans).toNat < MERKLE_RADIX := inMerkle_merkleNodeOf ans

theorem htChainM_add (l tree lf ch : Nat) : ∀ a b st nd, htChainM l tree lf ch st (a + b) nd =
    htChainM l tree lf ch st a nd >>= fun mid => htChainM l tree lf ch (st + a) b mid := by
  intro a
  induction a with
  | zero => intro b st nd; simp [htChainM]
  | succ a ih =>
    intro b st nd
    rw [Nat.succ_add]
    simp only [htChainM, bind_assoc]
    refine bind_congr fun ans => ?_
    rw [ih, show st + 1 + a = st + (a + 1) by omega]

theorem foldChainM_add (l tree lf ch : Nat) (es : List Node) : ∀ a b st nd, foldChainM l tree lf ch es st (a + b) nd =
    foldChainM l tree lf ch es st a nd >>= fun mid => foldChainM l tree lf ch es (st + a) b mid := by
  intro a
  induction a with
  | zero => intro b st nd; simp [foldChainM]
  | succ a ih =>
    intro b st nd
    rw [Nat.succ_add]
    simp only [foldChainM, bind_assoc]
    refine bind_congr fun ans => ?_
    rw [ih, show st + 1 + a = st + (a + 1) by omega]
theorem hiMaskOf_append (a b : List Node) : hiMaskOf (a ++ b) = hiMaskOf a + 2 ^ a.length * hiMaskOf b := by
  induction b using List.reverseRecOn with
  | nil => simp [hiMaskOf]
  | append_singleton b x ih => rw [← List.append_assoc, hiMaskOf_append_singleton, ih, hiMaskOf_append_singleton, List.length_append, pow_add]; ring
/-- `t` holds at `F + k` the registers that `s` had. -/
def FrameSaved (L : List (Reg × Nat)) (F : Nat) (s t : MachineState) : Prop := ∀ p ∈ L, t.getMem (BitVec.ofNat 64 (F + p.2)) = s.getReg p.1

theorem FrameSaved.keep {L : List (Reg × Nat)} {F : Nat} {s t u : MachineState} {rs : List (Nat × Nat)} (h : FrameSaved L F s t) (hm : MemEqOutside rs t u)
    (hL : ∀ p ∈ L, p.2 < 128) (hF : F + 128 ≤ 2 ^ 64) (ho : ∀ rng ∈ rs, rng.2 ≤ F ∨ F + 104 ≤ rng.1) (hL' : ∀ p ∈ L, p.2 < 104) : FrameSaved L F s u := fun p hp =>
  (hm _ fun rng hr => by have := ho rng hr; have := hL p hp; have := hL' p hp; rw [BitVec.toNat_ofNat]; omega).trans (h p hp)

def leafSave : List (Reg × Nat) :=
  [(.x1, 0), (.x8, 8), (.x9, 16), (.x18, 24), (.x19, 32), (.x20, 40), (.x21, 48), (.x22, 56), (.x24, 72), (.x27, 96)]
/-- Registers that `ht_leaf` changes before it restores them. -/
def leafAll : List Reg := callerClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24, .x27]

theorem leafFrame (F : Nat) :
    (BitVec.ofNat 64 (F + 128) + 18446744073709551488#64 : Word) = BitVec.ofNat 64 (F + 0) ∧
    (BitVec.ofNat 64 (F + 128) + 18446744073709551496#64 : Word) = BitVec.ofNat 64 (F + 8) ∧
    (BitVec.ofNat 64 (F + 128) + 18446744073709551504#64 : Word) = BitVec.ofNat 64 (F + 16) ∧
    (BitVec.ofNat 64 (F + 128) + 18446744073709551512#64 : Word) = BitVec.ofNat 64 (F + 24) ∧
    (BitVec.ofNat 64 (F + 128) + 18446744073709551520#64 : Word) = BitVec.ofNat 64 (F + 32) ∧
    (BitVec.ofNat 64 (F + 128) + 18446744073709551528#64 : Word) = BitVec.ofNat 64 (F + 40) ∧
    (BitVec.ofNat 64 (F + 128) + 18446744073709551536#64 : Word) = BitVec.ofNat 64 (F + 48) ∧
    (BitVec.ofNat 64 (F + 128) + 18446744073709551544#64 : Word) = BitVec.ofNat 64 (F + 56) ∧
    (BitVec.ofNat 64 (F + 128) + 18446744073709551560#64 : Word) = BitVec.ofNat 64 (F + 72) ∧
    (BitVec.ofNat 64 (F + 128) + 18446744073709551584#64 : Word) = BitVec.ofNat 64 (F + 96) :=
  ⟨below_sp F 128 _ _ (by norm_num),
    below_sp F 128 _ _ (by norm_num),
    below_sp F 128 _ _ (by norm_num),
    below_sp F 128 _ _ (by norm_num),
    below_sp F 128 _ _ (by norm_num),
    below_sp F 128 _ _ (by norm_num),
    below_sp F 128 _ _ (by norm_num),
    below_sp F 128 _ _ (by norm_num),
    below_sp F 128 _ _ (by norm_num),
    below_sp F 128 _ _ (by norm_num)⟩

#print axioms leafFrame

end Alias29.Images.FieldTree
