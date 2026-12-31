import Admission2752
import Alias29Query

/-! Section 3.7. Connect real RV64 SD instructions to the 2,752-byte
signing output. A trace names the indices written. The other steps may
compute the next word or change registers, provided they preserve the
output words. No order of the 344 stores is prescribed. -/

namespace Alias29.U2752.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (unpackWord unpackWord_packWords)

abbrev Signature := Bytes 2752
def addr (base j : Nat) : Word := BitVec.ofNat 64 (base + 8 * j)

theorem addr_nat {base j : Nat} (bound : base + 2752 ≤ MEMORY_BYTES) (hj : j < 344) :
    (addr base j).toNat = base + 8 * j := by
  unfold addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  unfold MEMORY_BYTES at bound
  omega

theorem access {base j : Nat} (align : base % 8 = 0)
    (bound : base + 2752 ≤ MEMORY_BYTES) (hj : j < 344) :
    accessValid (addr base j) 8 = true := by
  simp only [accessValid, rangeValid, addr_nat bound hj, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Word postconditions match the little-endian contest loader exactly. -/
theorem read_iff (s : MachineState) (base n : Nat) (sig : Bytes (8*n))
    (align : base % 8 = 0) (bound : base + 8*n ≤ MEMORY_BYTES) :
    readBuffer s base (8*n) = sig ↔
      ∀ j < n, s.getMem (addr base j) = unpackWord sig j := by
  have small : base + 8 * n < 2^64 := by unfold MEMORY_BYTES at bound; omega
  have bn : (BitVec.ofNat 64 base).toNat = base := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have packed := readBuffer_eq_packWords s (BitVec.ofNat 64 base) n
    (by rwa [bn]) (by rwa [bn])
  rw [bn] at packed
  have chunk (j : Nat) (hj : j < n) :
      unpackWord (readBuffer s base (8*n)) j = s.getMem (addr base j) := by
    rw [packed, addr, BitVec.ofNat_add]
    have e := unpackWord_packWords n
      (fun i => s.getMem (BitVec.ofNat 64 base + BitVec.ofNat 64 (8*i))) hj
    rw [← e]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [unpackWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast]
  constructor
  · rintro rfl j hj
    exact (chunk j hj).symm
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hj : i / 64 < n := by omega
    have e := congrArg (fun x : Word => x.getLsbD (i % 64))
      ((chunk _ hj).trans (h _ hj))
    simpa only [unpackWord, BitVec.getLsbD_extractLsb', Nat.mod_lt i (by decide : 0 < 64),
      decide_true, Bool.true_and, Nat.div_add_mod] using e

def put (s : MachineState) (sig : Signature) (i : Nat) : MachineState :=
  (s.setMem (addr 80 i) (unpackWord sig i)).setPC (s.pc + 4)

/-- The two counters record the steps and cycles *between* stores, including
the setup and return. Each named store contributes one more of each. -/
inductive Writes (image : Image) (sig : Signature) :
    List Nat → MachineState → Nat → Nat → MachineState → Prop where
  | nil (s) : Writes image sig [] s 0 0 s
  | gap {s t u k c m d ids}
      (run : Steps image s k c t)
      (keep : ∀ j < 344, t.getMem (addr 80 j) = s.getMem (addr 80 j))
      (tail : Writes image sig ids t m d u) :
      Writes image sig ids s (k+m) (c+d) u
  | sd {s u k c ids i} {base src : Reg} {off : BitVec 12}
      (hi : i < 344)
      (fetches : fetch image s = some (.base (.SD base src off)))
      (dst : s.getReg base + signExtend12 off = addr 80 i)
      (value : s.getReg src = unpackWord sig i)
      (tail : Writes image sig ids (put s sig i) k c u) :
      Writes image sig (i :: ids) s k c u

variable {image : Image} {sig : Signature} {ids : List Nat} {s t : MachineState} {k c : Nat}

theorem Writes.steps (run : Writes image sig ids s k c t) :
    Steps image s (ids.length + k) (ids.length + c) t := by
  induction run with
  | nil => exact .refl _
  | gap pre _ _ ih => exact (pre.trans ih).of_eq (by omega) (by omega)
  | @sd s u k c ids i base src off hi hf dst value _ ih =>
    have valid : memoryArgumentsValid s (.SD base src off) = true := by
      change accessValid (s.getReg base + signExtend12 off) 8 = true
      rw [dst]
      exact access (by decide) (by decide) hi
    have op : ordinaryStep s (.base (.SD base src off)) = some (put s sig i) := by
      change (if memoryArgumentsValid s (.SD base src off) then
        some (execInstrBr s (.SD base src off)) else none) = _
      rw [if_pos valid, execInstrBr, dst, value]
      rfl
    have one : Steps image s 1 1 (put s sig i) := .step hf op (.refl _)
    exact (one.trans ih).of_eq (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega)

theorem Writes.word (run : Writes image sig ids s k c t) (j : Nat) (hj : j < 344) :
    t.getMem (addr 80 j) =
      if j ∈ ids then unpackWord sig j else s.getMem (addr 80 j) := by
  induction run with
  | nil => simp
  | gap _ keep _ ih => rw [ih, keep j hj]
  | @sd s u k c ids i base src off hi _ _ _ _ ih =>
    rw [ih]
    by_cases eq : j = i
    · subst j
      simp [put]
    · have ne : addr 80 j ≠ addr 80 i := by
        intro e
        have en := congrArg BitVec.toNat e
        rw [addr_nat (by decide) hj, addr_nat (by decide) hi] at en
        omega
      simp [put, eq, MachineState.getMem_setMem_ne ne]

theorem Writes.output (run : Writes image sig ids s k c t)
    (cover : ∀ j < 344, j ∈ ids) :
    readOutput size layout .sign t = sig := by
  apply (read_iff t 80 344 sig (by decide) (by decide)).mpr
  intro j hj
  rw [run.word j hj, if_pos (cover j hj)]

/-- The 80,000 allowance used by the earlier PackOk contract leaves
79,656 steps and cycles for everything besides the output stores. -/
theorem Writes.bounded (run : Writes image sig ids s k c t)
    (perm : ids.Perm (List.range 344)) (hk : k ≤ 79656) (hc : c ≤ 79656) :
    Steps image s (344+k) (344+c) t ∧ 344+k ≤ 80000 ∧ 344+c ≤ 80000 ∧
      readOutput size layout .sign t = sig := by
  have len : ids.length = 344 := perm.length_eq.trans List.length_range
  exact ⟨run.steps.of_eq (by rw [len]) (by rw [len]), by omega, by omega,
    run.output (fun _ hj => perm.mem_iff.mpr (List.mem_range.mpr hj))⟩

#print axioms addr_nat
#print axioms access
#print axioms read_iff
#print axioms Writes.steps
#print axioms Writes.word
#print axioms Writes.output
#print axioms Writes.bounded
end Alias29.U2752.Pack

-- rss41002
