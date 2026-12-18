import Alias29Sim
/- Adapted from S2795/Wire and S2795/Machine/Base in the 2756 implementation. Query packing and hash input only. -/
namespace ShrincsGolfCandidate.S2795.Wire

open ShrincsGolf ShrincsGolfCandidate.S2795

/-! ### Word packing and extraction -/

def packWords (k : Nat) (w : Nat → BitVec 64) : BitVec (64 * k) :=
  BitVec.ofNat (64 * k) (∑ i ∈ Finset.range k, (w i).toNat * 2 ^ (64 * i))

def unpackWord {n : Nat} (v : BitVec n) (j : Nat) : BitVec 64 :=
  v.extractLsb' (64 * j) 64

private theorem sum_lt_pow (k : Nat) (w : Nat → BitVec 64) :
    (∑ i ∈ Finset.range k, (w i).toNat * 2 ^ (64 * i)) < 2 ^ (64 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_succ, pow_add]
    have hw : (w k).toNat + 1 ≤ 2 ^ 64 := (w k).isLt
    calc
      (∑ i ∈ Finset.range k, (w i).toNat * 2 ^ (64 * i)) + (w k).toNat * 2 ^ (64 * k)
        < 2 ^ (64 * k) + (w k).toNat * 2 ^ (64 * k) := Nat.add_lt_add_right ih _
      _ = ((w k).toNat + 1) * 2 ^ (64 * k) := by ring
      _ ≤ 2 ^ 64 * 2 ^ (64 * k) := Nat.mul_le_mul_right _ hw
      _ = 2 ^ (64 * k) * 2 ^ 64 := Nat.mul_comm _ _

theorem packWords_toNat (k : Nat) (w : Nat → BitVec 64) :
    (packWords k w).toNat = ∑ i ∈ Finset.range k, (w i).toNat * 2 ^ (64 * i) := by
  simp only [packWords, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (sum_lt_pow k w)

theorem unpackWord_packWords (k : Nat) (w : Nat → BitVec 64) {j : Nat} (hj : j < k) :
    unpackWord (packWords k w) j = w j := by
  apply BitVec.eq_of_toNat_eq
  simp only [unpackWord, BitVec.extractLsb'_toNat, packWords_toNat, Nat.shiftRight_eq_div_pow]
  have hsplit : (∑ i ∈ Finset.range k, (w i).toNat * 2 ^ (64 * i)) =
      (∑ i ∈ Finset.range j, (w i).toNat * 2 ^ (64 * i)) +
      (w j).toNat * 2 ^ (64 * j) +
      (∑ i ∈ Finset.range (k - (j + 1)), (w (j + 1 + i)).toNat * 2 ^ (64 * (j + 1 + i))) := by
    have h1 : k = (j + 1) + (k - (j + 1)) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
  rw [hsplit]
  have hlo : (∑ i ∈ Finset.range j, (w i).toNat * 2 ^ (64 * i)) < 2 ^ (64 * j) := sum_lt_pow j w
  have hhi : ∃ q, (∑ i ∈ Finset.range (k - (j + 1)), (w (j + 1 + i)).toNat * 2 ^ (64 * (j + 1 + i))) =
      q * 2 ^ 64 * 2 ^ (64 * j) := by
    refine ⟨∑ i ∈ Finset.range (k - (j + 1)), (w (j + 1 + i)).toNat * 2 ^ (64 * i), ?_⟩
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hexp : 64 * (j + 1 + i) = 64 * i + 64 + 64 * j := by omega
    rw [hexp, pow_add, pow_add]
    ring
  rcases hhi with ⟨q, hq⟩
  rw [hq]
  have hcomb : (∑ i ∈ Finset.range j, (w i).toNat * 2 ^ (64 * i)) +
      (w j).toNat * 2 ^ (64 * j) + q * 2 ^ 64 * 2 ^ (64 * j) =
      (∑ i ∈ Finset.range j, (w i).toNat * 2 ^ (64 * i)) +
      ((w j).toNat + q * 2 ^ 64) * 2 ^ (64 * j) := by ring
  rw [hcomb, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ (64 * j)),
      Nat.div_eq_of_lt hlo, Nat.zero_add, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (w j).isLt

def mkQuery (b : Nat) (hb : 1 ≤ b) (w : Nat → BitVec 64) : Query :=
  ⟨b - 1, BitVec.cast (by omega) (packWords (8 * b) w)⟩

theorem mkQuery_blocks (b : Nat) (hb : 1 ≤ b) (w : Nat → BitVec 64) :
    (mkQuery b hb w).blocks = b := by
  simp [mkQuery, Query.blocks]; omega

theorem query_word (b : Nat) (hb : 1 ≤ b) (w : Nat → BitVec 64) {j : Nat} (hj : j < 8 * b) :
    unpackWord (mkQuery b hb w).2 j = w j := by
  have hcast : unpackWord (mkQuery b hb w).2 j = unpackWord (packWords (8 * b) w) j := by
    apply BitVec.eq_of_toNat_eq
    simp [mkQuery, unpackWord]
  rw [hcast, unpackWord_packWords (8 * b) w hj]
end ShrincsGolfCandidate.S2795.Wire
namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false
theorem extractByte_getLsbD (w : Word) (pos i : Nat) :
    (extractByte w pos).getLsbD i = (decide (i < 8) && w.getLsbD (pos * 8 + i)) := by
  unfold extractByte
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    Nat.add_comm]
private theorem byte_sum_lt (n : Nat) (f : Nat → BitVec 8) :
    (∑ i ∈ Finset.range n, (f i).toNat * 2 ^ (8 * i)) < 2 ^ (8 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_succ, pow_add]
    have hf : (f n).toNat + 1 ≤ 2 ^ 8 := (f n).isLt
    calc
      (∑ i ∈ Finset.range n, (f i).toNat * 2 ^ (8 * i)) + (f n).toNat * 2 ^ (8 * n)
        < 2 ^ (8 * n) + (f n).toNat * 2 ^ (8 * n) := Nat.add_lt_add_right ih _
      _ = ((f n).toNat + 1) * 2 ^ (8 * n) := by ring
      _ ≤ 2 ^ 8 * 2 ^ (8 * n) := Nat.mul_le_mul_right _ hf
      _ = 2 ^ (8 * n) * 2 ^ 8 := Nat.mul_comm _ _

theorem readBuffer_toNat (s : MachineState) (base n : Nat) :
    (readBuffer s base n).toNat =
      ∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (base + i))).toNat * 2 ^ (8 * i) := by
  unfold readBuffer; rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (byte_sum_lt n _)

theorem readBuffer_extractByte (s : MachineState) (base n j : Nat) (hj : j < n) :
    (readBuffer s base n).extractLsb' (8 * j) 8 = s.getByte (BitVec.ofNat 64 (base + j)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, readBuffer_toNat, Nat.shiftRight_eq_div_pow]
  set f : Nat → BitVec 8 := fun i => s.getByte (BitVec.ofNat 64 (base + i))
  have hsplit : (∑ i ∈ Finset.range n, (f i).toNat * 2 ^ (8 * i)) =
      (∑ i ∈ Finset.range j, (f i).toNat * 2 ^ (8 * i)) +
      (f j).toNat * 2 ^ (8 * j) +
      (∑ i ∈ Finset.range (n - (j + 1)), (f (j + 1 + i)).toNat * 2 ^ (8 * (j + 1 + i))) := by
    have h1 : n = (j + 1) + (n - (j + 1)) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
  rw [hsplit]
  have hlo : (∑ i ∈ Finset.range j, (f i).toNat * 2 ^ (8 * i)) < 2 ^ (8 * j) := byte_sum_lt j f
  have hhi : ∃ q, (∑ i ∈ Finset.range (n - (j + 1)), (f (j + 1 + i)).toNat * 2 ^ (8 * (j + 1 + i))) =
      q * 2 ^ 8 * 2 ^ (8 * j) := by
    refine ⟨∑ i ∈ Finset.range (n - (j + 1)), (f (j + 1 + i)).toNat * 2 ^ (8 * i), ?_⟩
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [show 8 * (j + 1 + i) = 8 * i + 8 + 8 * j by omega, pow_add, pow_add]; ring
  rcases hhi with ⟨q, hq⟩; rw [hq]
  have hcomb : (∑ i ∈ Finset.range j, (f i).toNat * 2 ^ (8 * i)) +
      (f j).toNat * 2 ^ (8 * j) + q * 2 ^ 8 * 2 ^ (8 * j) =
      (∑ i ∈ Finset.range j, (f i).toNat * 2 ^ (8 * i)) +
      ((f j).toNat + q * 2 ^ 8) * 2 ^ (8 * j) := by ring
  rw [hcomb, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ (8 * j)),
    Nat.div_eq_of_lt hlo, Nat.zero_add, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (f j).isLt

theorem readBuffer_getLsbD (s : MachineState) (base n i : Nat) (hi : i < 8 * n) :
    (readBuffer s base n).getLsbD i =
      (s.getByte (BitVec.ofNat 64 (base + i / 8))).getLsbD (i % 8) := by
  have hbyte := readBuffer_extractByte s base n (i / 8) (by omega)
  have hbit := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) hbyte
  have hlt8 : i % 8 < 8 := Nat.mod_lt i (by decide)
  have hdivmod : 8 * (i / 8) + i % 8 = i := by omega
  simpa [BitVec.getLsbD_extractLsb', hlt8, hdivmod] using hbit

theorem getByte_aligned_eq (s : MachineState) (src : Word) (hal : src.toNat % 8 = 0)
    (m b : Nat) (hb : b < 8) (hbound : src.toNat + 8 * m + b < 2 ^ 64) :
    s.getByte (BitVec.ofNat 64 (src.toNat + (8 * m + b))) =
      extractByte (s.getMem (src + BitVec.ofNat 64 (8 * m))) b := by
  have haddr : BitVec.ofNat 64 (src.toNat + (8 * m + b)) = src + BitVec.ofNat 64 (8 * m + b) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [haddr]; unfold MachineState.getByte
  obtain ⟨h1, h2⟩ := aligned_add src (BitVec.ofNat 64 (8 * m + b)) hal
  rw [h1, h2, byteOffset_eq]
  have hlt : (BitVec.ofNat 64 (8 * m + b)).toNat = 8 * m + b := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  congr 2
  · congr 1; apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hlt, BitVec.toNat_ofNat]; omega
  · rw [hlt]; omega

theorem readBuffer_eq_packWords (s : MachineState) (src : Word) (k : Nat)
    (hal : src.toNat % 8 = 0) (hbound : src.toNat + 8 * k < 2 ^ 64) :
    readBuffer s src.toNat (8 * k) =
      (Wire.packWords k (fun j => s.getMem (src + BitVec.ofNat 64 (8 * j)))).cast (by ring) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD s src.toNat (8 * k) i hi, BitVec.getLsbD_cast]
  set wIdx := i / 64
  set bIdx := (i / 8) % 8
  set bitIdx := i % 8
  have hwIdx : wIdx < k := by omega
  have hbIdx : bIdx < 8 := Nat.mod_lt _ (by decide)
  have hbitIdx : bitIdx < 8 := Nat.mod_lt _ (by decide)
  have hdiv : i / 8 = 8 * wIdx + bIdx := by omega
  rw [hdiv, getByte_aligned_eq s src hal wIdx bIdx hbIdx (by omega), extractByte_getLsbD]
  simp only [hbitIdx, decide_true, Bool.true_and]
  have hunp := Wire.unpackWord_packWords k
    (fun j => s.getMem (src + BitVec.ofNat 64 (8 * j))) hwIdx
  have hbit := congrArg (fun w : Word => w.getLsbD (bIdx * 8 + bitIdx)) hunp
  have hlt64 : bIdx * 8 + bitIdx < 64 := by omega
  have heq_i : 64 * wIdx + (bIdx * 8 + bitIdx) = i := by omega
  rw [← hbit]
  simp [Wire.unpackWord, hlt64, heq_i]

theorem hashArgumentsValid_of (s : MachineState) (src dst : Word) (b : Nat)
    (h10 : s.getReg .x10 = src) (h11 : s.getReg .x11 = BitVec.ofNat 64 (64 * b))
    (h12 : s.getReg .x12 = dst) (hb : 1 ≤ b)
    (hsrc_al : src.toNat % 8 = 0) (hsrc_rng : src.toNat + 64 * b ≤ MEMORY_BYTES)
    (hdst_al : dst.toNat % 8 = 0) (hdst_rng : dst.toNat + 32 ≤ MEMORY_BYTES) :
    hashArgumentsValid s = true := by
  unfold hashArgumentsValid rangeValid
  have h64b : 64 * b < 2 ^ 64 := lt_of_le_of_lt (by omega : 64 * b ≤ MEMORY_BYTES) (by decide)
  rw [h10, h11, h12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64b]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨hsrc_al, by omega, by omega⟩, hsrc_rng⟩, hdst_al⟩, hdst_rng⟩

/-- Unified bridge from `Riscv.hashInput` to `Wire.mkQuery` for any block count `b ≥ 1`. -/
theorem hashInput_eq_mkQuery (s : MachineState) (src : Word) (b : Nat) (hb : 1 ≤ b)
    (w : Nat → Word)
    (h10 : s.getReg .x10 = src) (h11 : s.getReg .x11 = BitVec.ofNat 64 (64 * b))
    (hal : src.toNat % 8 = 0) (hbound : src.toNat + 64 * b < 2 ^ 64)
    (hm : ∀ j < 8 * b, s.getMem (src + BitVec.ofNat 64 (8 * j)) = w j) :
    hashInput s = Wire.mkQuery b hb w := by
  unfold hashInput Wire.mkQuery
  have h64b : 64 * b < 2 ^ 64 := by omega
  have hn : (s.getReg .x11).toNat / 64 - 1 = b - 1 := by
    rw [h11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64b]; omega
  dsimp only
  rw [h10]
  generalize (s.getReg .x11).toNat / 64 - 1 = N at hn ⊢
  subst hn
  refine Sigma.ext rfl (heq_of_eq ?_)
  have hrb := readBuffer_eq_packWords s src (8 * b) hal (by omega)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  dsimp only at hi
  have hi' : i < 8 * (8 * (8 * b)) := by omega
  have hbit : (readBuffer s src.toNat (64 * (b - 1 + 1))).getLsbD i =
      (readBuffer s src.toNat (8 * (8 * b))).getLsbD i := by
    rw [readBuffer_getLsbD _ _ _ _ hi, readBuffer_getLsbD _ _ _ _ hi']
  rw [hbit, hrb, BitVec.getLsbD_cast, BitVec.getLsbD_cast]
  have hpw : Wire.packWords (8 * b) (fun j => s.getMem (src + BitVec.ofNat 64 (8 * j))) =
      Wire.packWords (8 * b) w := by
    unfold Wire.packWords; congr 1
    apply Finset.sum_congr rfl; intro j hj
    dsimp only; rw [hm j (Finset.mem_range.mp hj)]
  rw [hpw]
end ShrincsGolfCandidate.S2795.Machine.Base
