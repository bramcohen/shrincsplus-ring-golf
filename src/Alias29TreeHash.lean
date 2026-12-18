import Alias29TreeCoef
/- Adapted from 2756 Match/Machine/TreeLeafField and S2795/Machine helpers. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
abbrev TAG_CIRCUIT : Nat := 0
abbrev HI_A : Nat := 131
abbrev HI_1 : Nat := 135
abbrev MERKLE_RADIX : Nat := HI_A * 2 ^ 120
abbrev ADDR_HOUT : Word := 0x1040#64
abbrev ADDR_HBUF : Word := 0x1000#64
def InMerkle (x : Node) : Prop := x.toNat < MERKLE_RADIX
def chainNodeOf (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 121)
def step1NodeOf (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_1) * 2 ^ 121)
def merkleNodeOf (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 120).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 120)
def hiMaskOf (nodes : List Node) : Nat :=
  (nodes.zipIdx).foldl (fun acc (nd, i) => acc + nodeHiBit nd * 2 ^ i) 0
def nodesPayloadWord (nodes : List Node) (j : Nat) : BitVec 64 :=
  match nodes[j / 2]? with
  | none => 0
  | some nd => if j % 2 = 0 then nodeLo0 nd else nodeLo1 nd
def wireCircuit (blocks : Nat) (hb : 1 ≤ blocks)
    (kind layer word1 idx1 idx2 step : Nat) (nodes : List Node) : Query :=
  mkQuery blocks hb fun w =>
    if w = 0 then packHdr0 TAG_CIRCUIT kind layer idx1 idx2 step (hiMaskOf nodes)
    else if w = 1 then BitVec.ofNat 64 word1
    else nodesPayloadWord nodes (w - 2)
theorem hiMaskOf_singleton (nd : Node) : hiMaskOf [nd] = nodeHiBit nd := by
  simp [hiMaskOf]

theorem hiMaskOf_pair (l r : Node) : hiMaskOf [l, r] = nodeHiBit l + 2 * nodeHiBit r := by
  simp [hiMaskOf]; ring

theorem nodeHiBit_lt2 (nd : Node) : nodeHiBit nd < 2 := by
  unfold nodeHiBit; split <;> decide

theorem packHdr0_base_lt (kind layer idx1 idx2 : Nat) :
    (0 % 256) + (kind % 16) * 2 ^ 8 + (layer % 16) * 2 ^ 12 +
    (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 < 2 ^ 33 := by
  have h1 : kind % 16 < 16 := Nat.mod_lt _ (by decide)
  have h2 : layer % 16 < 16 := Nat.mod_lt _ (by decide)
  have h3 : idx1 % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have h4 : idx2 % 32 < 32 := Nat.mod_lt _ (by decide)
  omega

theorem packHdr0_step_lt (kind layer idx1 idx2 step : Nat) :
    (0 % 256) + (kind % 16) * 2 ^ 8 + (layer % 16) * 2 ^ 12 +
    (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 + (step % 128) * 2 ^ 33 < 2 ^ 40 := by
  have hb := packHdr0_base_lt kind layer idx1 idx2
  have hs : step % 128 < 128 := Nat.mod_lt _ (by decide)
  omega

private theorem add_zero_mod_mul (a m b : Nat) : a + (0 % m) * b = a := by simp

theorem packHdr0_or_step (kind layer idx1 idx2 step : Nat) (hstep : step < 128) :
    packHdr0 0 kind layer idx1 idx2 0 0 ||| (BitVec.ofNat 64 step <<< 33) =
      packHdr0 0 kind layer idx1 idx2 step 0 := by
  have hbase : packHdr0 0 kind layer idx1 idx2 0 0 =
      BitVec.ofNat 64 ((0 % 256) + (kind % 16) * 2 ^ 8 + (layer % 16) * 2 ^ 12 +
        (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28) := by
    unfold packHdr0; apply congrArg (BitVec.ofNat 64)
    rw [add_zero_mod_mul, add_zero_mod_mul]
  have hdst : packHdr0 0 kind layer idx1 idx2 step 0 =
      BitVec.ofNat 64 ((0 % 256) + (kind % 16) * 2 ^ 8 + (layer % 16) * 2 ^ 12 +
        (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 + step * 2 ^ 33) := by
    unfold packHdr0; apply congrArg (BitVec.ofNat 64)
    rw [add_zero_mod_mul, Nat.mod_eq_of_lt hstep]
  rw [hbase, hdst]
  have hlt : step * 2 ^ 33 < 2 ^ 64 := by
    have h1 : step * 2 ^ 33 < 2 ^ 7 * 2 ^ 33 := Nat.mul_lt_mul_of_pos_right hstep (Nat.pow_pos (by decide))
    have h2 : (2 : Nat) ^ 7 * 2 ^ 33 ≤ 2 ^ 64 := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide)
    exact lt_of_lt_of_le h1 h2
  exact bv_or_shift_eq_add (packHdr0_base_lt kind layer idx1 idx2) (by decide) hlt

theorem packHdr0_add_step (kind layer idx1 idx2 step : Nat) (hstep : step + 1 < 128) :
    packHdr0 0 kind layer idx1 idx2 step 0 + (1#64 <<< 33) =
      packHdr0 0 kind layer idx1 idx2 (step + 1) 0 := by
  have hsh : (1#64 <<< 33 : Word) = BitVec.ofNat 64 (2 ^ 33) := by
    apply BitVec.eq_of_toNat_eq; simp
  have hlhs : packHdr0 0 kind layer idx1 idx2 step 0 =
      BitVec.ofNat 64 ((0 % 256) + (kind % 16) * 2 ^ 8 + (layer % 16) * 2 ^ 12 +
        (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 + step * 2 ^ 33) := by
    unfold packHdr0; apply congrArg (BitVec.ofNat 64)
    rw [add_zero_mod_mul, Nat.mod_eq_of_lt (by omega : step < 128)]
  have hrhs : packHdr0 0 kind layer idx1 idx2 (step + 1) 0 =
      BitVec.ofNat 64 ((0 % 256) + (kind % 16) * 2 ^ 8 + (layer % 16) * 2 ^ 12 +
        (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 + (step + 1) * 2 ^ 33) := by
    unfold packHdr0; apply congrArg (BitVec.ofNat 64)
    rw [add_zero_mod_mul, Nat.mod_eq_of_lt hstep]
  rw [hlhs, hrhs, hsh, bv_ofNat_add]
  apply congrArg (BitVec.ofNat 64)
  rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]

theorem packHdr0_or_hiMask (kind layer idx1 idx2 step hiMask : Nat) (hhi : hiMask < 2 ^ 24) :
    packHdr0 0 kind layer idx1 idx2 step 0 ||| (BitVec.ofNat 64 hiMask <<< 40) =
      packHdr0 0 kind layer idx1 idx2 step hiMask := by
  have hbase : packHdr0 0 kind layer idx1 idx2 step 0 =
      BitVec.ofNat 64 ((0 % 256) + (kind % 16) * 2 ^ 8 + (layer % 16) * 2 ^ 12 +
        (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 + (step % 128) * 2 ^ 33) := by
    unfold packHdr0; apply congrArg (BitVec.ofNat 64)
    rw [add_zero_mod_mul]
  have hdst : packHdr0 0 kind layer idx1 idx2 step hiMask =
      BitVec.ofNat 64 ((0 % 256) + (kind % 16) * 2 ^ 8 + (layer % 16) * 2 ^ 12 +
        (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 + (step % 128) * 2 ^ 33 + hiMask * 2 ^ 40) := by
    unfold packHdr0; apply congrArg (BitVec.ofNat 64)
    rw [Nat.mod_eq_of_lt hhi]
  rw [hbase, hdst]
  have hlt64 : hiMask * 2 ^ 40 < 2 ^ 64 := by
    have h64 : (2 : Nat) ^ 64 = 2 ^ 24 * 2 ^ 40 := by rw [← pow_add]
    have : hiMask * 2 ^ 40 < 2 ^ 24 * 2 ^ 40 := Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by decide))
    linarith
  exact bv_or_shift_eq_add (packHdr0_step_lt kind layer idx1 idx2 step) (by decide) hlt64
private theorem nat_mod_pow_add (n a b : Nat) :
    n % 2 ^ (a + b) = n % 2 ^ a + (n / 2 ^ a % 2 ^ b) * 2 ^ a := by
  rw [pow_add, Nat.mod_mul, Nat.mul_comm]

/-- Generic 121-bit + top-radix (`H ∈ {132, 134}`) node decomposition matching `hout_node_c1`. -/
theorem node_c1_parts (ans : BitVec 256) (H : Nat) (hH0 : 0 < H) (hH256 : H < 256) :
    let nd : Node := BitVec.ofNat 129
      ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % H) * 2 ^ 121)
    let q : Word := rv64_remu (ans.extractLsb' 128 64) (BitVec.ofNat 64 H)
    nodeLo0 nd = ans.extractLsb' 0 64 ∧
    nodeLo1 nd = (((ans.extractLsb' 64 64) <<< 7) >>> 7) ||| (q <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit nd) = q >>> 7 := by
  intro nd q
  have hH64 : (BitVec.ofNat 64 H).toNat = H := bv_ofNat_toNat_of_lt (by omega)
  have hHne : BitVec.ofNat 64 H ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [hH64] at this; simp at this; omega
  have hq : q.toNat = (ans.extractLsb' 128 64).toNat % H := by
    simpa [q, hH64] using rv64_remu_toNat (ans.extractLsb' 128 64) (BitVec.ofNat 64 H) hHne
  have hq_lt : q.toNat < 256 := by rw [hq]; exact lt_trans (Nat.mod_lt _ hH0) hH256
  have hnd_lt : (ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % H) * 2 ^ 121 < 2 ^ 129 := by
    have h1 := (ans.extractLsb' 0 121).isLt
    have h2 : (ans.extractLsb' 128 64).toNat % H + 1 ≤ 256 := lt_trans (Nat.mod_lt _ hH0) hH256
    have h3 : ((ans.extractLsb' 128 64).toNat % H + 1) * 2 ^ 121 ≤ 256 * 2 ^ 121 :=
      Nat.mul_le_mul_right _ h2
    have h4 : 256 * 2 ^ 121 = 2 ^ 129 := by rw [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_add]
    linarith
  have hnd_toNat : nd.toNat = (ans.extractLsb' 0 121).toNat + q.toNat * 2 ^ 121 := by
    simp only [nd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnd_lt, hq]
  have h121 : (ans.extractLsb' 0 121).toNat =
      (ans.extractLsb' 0 64).toNat + ((ans.extractLsb' 64 64).toNat % 2 ^ 57) * 2 ^ 64 := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow,
      pow_zero, Nat.div_one]
    have h2 : (ans.toNat / 2 ^ 64 % 2 ^ 64) % 2 ^ 57 = (ans.toNat / 2 ^ 64) % 2 ^ 57 :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
    rw [h2]; exact nat_mod_pow_add ans.toNat 64 57
  have h121_mul : (2 : Nat) ^ 121 = 2 ^ 57 * 2 ^ 64 := by rw [← pow_add]
  have h64_mul : (2 : Nat) ^ 64 = 128 * 2 ^ 57 := by rw [show (128 : Nat) = 2 ^ 7 by rfl, ← pow_add]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hnd_toNat, h121]
    have hmul : ((ans.extractLsb' 64 64).toNat % 2 ^ 57) * 2 ^ 64 + q.toNat * 2 ^ 121 =
        ((ans.extractLsb' 64 64).toNat % 2 ^ 57 + q.toNat * 2 ^ 57) * 2 ^ 64 := by
      rw [h121_mul]; ring
    rw [Nat.add_assoc, hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ans.extractLsb' 0 64).isLt]
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hnd_toNat, h121]
    have hmul : ((ans.extractLsb' 64 64).toNat % 2 ^ 57) * 2 ^ 64 + q.toNat * 2 ^ 121 =
        ((ans.extractLsb' 64 64).toNat % 2 ^ 57 + q.toNat * 2 ^ 57) * 2 ^ 64 := by
      rw [h121_mul]; ring
    rw [Nat.add_assoc, hmul, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt (ans.extractLsb' 0 64).isLt, Nat.zero_add]
    rw [BitVec.toNat_or, bv_shl_shr_toNat _ 7 (by decide), BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq]
    have hq_mod : q.toNat * 2 ^ 57 % 2 ^ 64 = (q.toNat % 128) * 2 ^ 57 := by
      rw [h64_mul, Nat.mul_mod_mul_right]
    rw [show (64 - 7 : Nat) = 57 by rfl, hq_mod]
    have hlor : ((ans.extractLsb' 64 64).toNat % 2 ^ 57) ||| ((q.toNat % 128) * 2 ^ 57) =
        (ans.extractLsb' 64 64).toNat % 2 ^ 57 + (q.toNat % 128) * 2 ^ 57 := by
      simpa only [Nat.shiftLeft_eq] using
        nat_lor_eq_add_of_shift (b := q.toNat % 128) (Nat.mod_lt (ans.extractLsb' 64 64).toNat (by positivity : 0 < 2 ^ 57))
    rw [hlor]
    have hq_split : q.toNat = q.toNat % 128 + 128 * (q.toNat / 128) := (Nat.mod_add_div _ 128).symm
    conv_lhs => rw [hq_split]
    have hrew : (ans.extractLsb' 64 64).toNat % 2 ^ 57 + (q.toNat % 128 + 128 * (q.toNat / 128)) * 2 ^ 57 =
        ((ans.extractLsb' 64 64).toNat % 2 ^ 57 + (q.toNat % 128) * 2 ^ 57) + (q.toNat / 128) * 2 ^ 64 := by
      rw [h64_mul]; ring
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
    have hlt1 : (ans.extractLsb' 64 64).toNat % 2 ^ 57 < 2 ^ 57 := Nat.mod_lt _ (by positivity)
    have hlt2 : q.toNat % 128 + 1 ≤ 128 := Nat.mod_lt _ (by decide)
    have hlt3 : (q.toNat % 128 + 1) * 2 ^ 57 ≤ 128 * 2 ^ 57 := Nat.mul_le_mul_right _ hlt2
    linarith
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 7 = 128 by rfl]
    unfold nodeHiBit
    have hbit : nd.getLsbD 128 = decide (q.toNat / 128 = 1) := by
      rw [BitVec.getLsbD, hnd_toNat]
      have hdiv : ((ans.extractLsb' 0 121).toNat + q.toNat * 2 ^ 121) / 2 ^ 128 = q.toNat / 128 := by
        have h128 : (2 : Nat) ^ 128 = 2 ^ 121 * 128 := by
          change 2 ^ (121 + 7) = 2 ^ 121 * 2 ^ 7; exact pow_add 2 121 7
        rw [h128, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt (ans.extractLsb' 0 121).isLt, Nat.zero_add]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.one_and_eq_mod_two]
      have hq2 : q.toNat / 128 < 2 := by omega
      cases hqcase : q.toNat / 128 with
      | zero => rfl
      | succ k =>
        have hk0 : k = 0 := by omega
        subst hk0; rfl
    rw [hbit]
    have hq2 : q.toNat / 128 < 2 := by omega
    by_cases h1 : q.toNat / 128 = 1
    · simp [h1]
    · have h0 : q.toNat / 128 = 0 := by omega
      simp [h0]
theorem chainNodeOf_parts (ans : BitVec 256) :
    let q : Word := rv64_remu (ans.extractLsb' 128 64) 131#64
    nodeLo0 (chainNodeOf ans) = ans.extractLsb' 0 64 ∧
    nodeLo1 (chainNodeOf ans) = (((ans.extractLsb' 64 64) <<< 7) >>> 7) ||| (q <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) = q >>> 7 :=
  node_c1_parts ans HI_A (by decide) (by decide)

theorem step1NodeOf_parts (ans : BitVec 256) :
    let q : Word := rv64_remu (ans.extractLsb' 128 64) 135#64
    nodeLo0 (step1NodeOf ans) = ans.extractLsb' 0 64 ∧
    nodeLo1 (step1NodeOf ans) = (((ans.extractLsb' 64 64) <<< 7) >>> 7) ||| (q <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit (step1NodeOf ans)) = q >>> 7 :=
  node_c1_parts ans HI_1 (by decide) (by decide)

theorem merkleNodeOf_toNat (ans : BitVec 256) :
    (merkleNodeOf ans).toNat = (ans.extractLsb' 0 120).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 120 := by
  unfold merkleNodeOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (ans.extractLsb' 0 120).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_A < HI_A := Nat.mod_lt _ (by decide)
  have e : HI_A = 131 := rfl
  omega
theorem inMerkle_merkleNodeOf (ans : BitVec 256) : InMerkle (merkleNodeOf ans) := by
  unfold InMerkle; rw [merkleNodeOf_toNat]
  have h1 := (ans.extractLsb' 0 120).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_A < HI_A := Nat.mod_lt _ (by decide)
  have e : HI_A = 131 := rfl
  have e' : MERKLE_RADIX = 131 * 2 ^ 120 := rfl
  omega
theorem merkle_hiBit_zero {x : Node} (hx : InMerkle x) : nodeHiBit x = 0 := by
  unfold nodeHiBit
  have hbit : x.getLsbD 128 = false := by
    rw [← BitVec.testBit_toNat]
    exact Nat.testBit_lt_two_pow (lt_trans hx (by decide))
  rw [hbit]; rfl

theorem merkleNodeOf_parts (ans : BitVec 256) :
    let q : Word := rv64_remu (ans.extractLsb' 128 64) 131#64
    nodeLo0 (merkleNodeOf ans) = ans.extractLsb' 0 64 ∧
    nodeLo1 (merkleNodeOf ans) = (((ans.extractLsb' 64 64) <<< 8) >>> 8) ||| (q <<< 56) ∧
    BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) = 0#64 := by
  intro q
  have hq : q.toNat = (ans.extractLsb' 128 64).toNat % HI_A := rv64_remu_toNat (ans.extractLsb' 128 64) 131#64 (by decide)
  have hq_lt : q.toNat < 256 := by
    have h1 := Nat.mod_lt (ans.extractLsb' 128 64).toNat (show 0 < HI_A by decide)
    have h2 : HI_A = 131 := rfl
    omega
  have hnd_toNat : (merkleNodeOf ans).toNat = (ans.extractLsb' 0 120).toNat + q.toNat * 2 ^ 120 := by
    rw [merkleNodeOf_toNat, hq]
  have h120 : (ans.extractLsb' 0 120).toNat =
      (ans.extractLsb' 0 64).toNat + ((ans.extractLsb' 64 64).toNat % 2 ^ 56) * 2 ^ 64 := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow,
      pow_zero, Nat.div_one]
    have h2 : (ans.toNat / 2 ^ 64 % 2 ^ 64) % 2 ^ 56 = (ans.toNat / 2 ^ 64) % 2 ^ 56 :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
    rw [h2]; omega
  have h120_mul : (2 : Nat) ^ 120 = 2 ^ 56 * 2 ^ 64 := by rw [← pow_add]
  have h64_mul : (2 : Nat) ^ 64 = 256 * 2 ^ 56 := by rw [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_add]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hnd_toNat, h120]
    have hmul : ((ans.extractLsb' 64 64).toNat % 2 ^ 56) * 2 ^ 64 + q.toNat * 2 ^ 120 =
        ((ans.extractLsb' 64 64).toNat % 2 ^ 56 + q.toNat * 2 ^ 56) * 2 ^ 64 := by
      rw [h120_mul]; ring
    rw [Nat.add_assoc, hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ans.extractLsb' 0 64).isLt]
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hnd_toNat, h120]
    have hmul : ((ans.extractLsb' 64 64).toNat % 2 ^ 56) * 2 ^ 64 + q.toNat * 2 ^ 120 =
        ((ans.extractLsb' 64 64).toNat % 2 ^ 56 + q.toNat * 2 ^ 56) * 2 ^ 64 := by
      rw [h120_mul]; ring
    rw [Nat.add_assoc, hmul, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt (ans.extractLsb' 0 64).isLt, Nat.zero_add]
    rw [BitVec.toNat_or, bv_shl_shr_toNat _ 8 (by decide), BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq]
    have hq_mul_lt : q.toNat * 2 ^ 56 < 2 ^ 64 := by
      have : (q.toNat + 1) * 2 ^ 56 ≤ 256 * 2 ^ 56 := Nat.mul_le_mul_right _ hq_lt
      linarith [show (0 : Nat) < 2 ^ 56 by positivity]
    have hlor : ((ans.extractLsb' 64 64).toNat % 2 ^ 56) ||| (q.toNat * 2 ^ 56) =
        (ans.extractLsb' 64 64).toNat % 2 ^ 56 + q.toNat * 2 ^ 56 := by
      simpa only [Nat.shiftLeft_eq] using
        nat_lor_eq_add_of_shift (b := q.toNat) (Nat.mod_lt (ans.extractLsb' 64 64).toNat (by positivity : 0 < 2 ^ 56))
    rw [show (64 - 8 : Nat) = 56 by rfl, Nat.mod_eq_of_lt hq_mul_lt, hlor, Nat.mod_eq_of_lt]
    have hlt1 : (ans.extractLsb' 64 64).toNat % 2 ^ 56 < 2 ^ 56 := Nat.mod_lt _ (by positivity)
    have hlt2 : (q.toNat + 1) * 2 ^ 56 ≤ 256 * 2 ^ 56 := Nat.mul_le_mul_right _ hq_lt
    linarith
  · rw [merkle_hiBit_zero (inMerkle_merkleNodeOf ans)]
def chainIdeal (kind layer idx1 idx2 word1 : Nat) (useStep1 : Bool) :
    Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, steps + 1, nd => do
      let ans ← hQuery (wireCircuit 1 le_rfl kind layer word1 idx1 idx2 start [nd])
      let nd' := if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans
      chainIdeal kind layer idx1 idx2 word1 useStep1 (start + 1) steps nd'


#print axioms chainNodeOf_parts
#print axioms merkleNodeOf_parts

end Alias29.Images.FieldTree
