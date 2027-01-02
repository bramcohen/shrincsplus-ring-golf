import Alias29Query
import Alias29StartBase

/-! §3.4. A public reference path step with a single call and return.
The arguments use the two-child packet of `Alias29SrHash.hashMergePacket`.
The output uses the radix-131 Merkle node of `Alias29TreeHash`. The code
below is independent of the excluded sections and the candidate image. -/

namespace Alias29.U2752.PathMerge
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
set_option autoImplicit false
set_option maxRecDepth 6000

/-- The caller supplies the low 40 header bits and the second word.
In verifier order, left and right can both have bit 128 set. -/
structure Pair where
  header : BitVec 40
  indexWord : Word
  left : BitVec 129
  right : BitVec 129

def high (x : BitVec 129) : Nat := if x.getLsbD 128 then 1 else 0

def Pair.words (p : Pair) : Nat → Word
  | 0 => BitVec.ofNat 64 (p.header.toNat + (high p.left + 2 * high p.right) * 2^40)
  | 1 => p.indexWord
  | 2 => p.left.extractLsb' 0 64
  | 3 => p.left.extractLsb' 64 64
  | 4 => p.right.extractLsb' 0 64
  | 5 => p.right.extractLsb' 64 64
  | _ => 0

def Pair.query (p : Pair) : Query := mkQuery 1 le_rfl p.words

def Args (s : MachineState) (p : Pair) :=
  s.getReg .x10 = BitVec.ofNat 64 p.header.toNat ∧ s.getReg .x11 = p.indexWord ∧
  s.getReg .x12 = p.left.extractLsb' 0 64 ∧ s.getReg .x13 = p.left.extractLsb' 64 64 ∧
  s.getReg .x14 = BitVec.ofNat 64 (high p.left) ∧
  s.getReg .x15 = p.right.extractLsb' 0 64 ∧ s.getReg .x16 = p.right.extractLsb' 64 64 ∧
  s.getReg .x17 = BitVec.ofNat 64 (high p.right)

theorem header_word (s : MachineState) (p : Pair) (args : Args s p) :
    (((s.getReg .x17 <<< (1 : Nat)) ||| s.getReg .x14) <<< (40 : Nat)) ||| s.getReg .x10 =
      p.words 0 := by
  obtain ⟨a, _, _, _, b, _, _, c⟩ := args
  have mask : (BitVec.ofNat 64 (high p.right) <<< (1 : Nat)) ||| BitVec.ofNat 64 (high p.left) =
      BitVec.ofNat 64 (high p.left + 2 * high p.right) := by
    unfold high
    split <;> split <;> decide
  rw [a, b, c, mask, BitVec.or_comm]
  exact bv_or_shift_eq_add p.header.isLt (by decide) (by unfold high; split <;> split <;> decide)

/-- `packHdr0` with tag zero, before inserting the child bits. -/
def circuit (kind layer word1 idx1 idx2 step : Nat) (l r : BitVec 129) : Pair :=
  ⟨BitVec.ofNat 40 (kind % 16 * 2^8 + layer % 16 * 2^12 + idx1 % 4096 * 2^16 +
    idx2 % 32 * 2^28 + step % 128 * 2^33), BitVec.ofNat 64 word1, l, r⟩

theorem circuit_header (kind layer word1 idx1 idx2 step : Nat) (l r : BitVec 129) :
    (circuit kind layer word1 idx1 idx2 step l r).words 0 =
      BitVec.ofNat 64 (kind % 16 * 2^8 + layer % 16 * 2^12 + idx1 % 4096 * 2^16 +
        idx2 % 32 * 2^28 + step % 128 * 2^33 + (high l + 2*high r) % (2^24) * 2^40) := by
  have small : high l + 2 * high r < 2^24 := by unfold high; split <;> split <;> decide
  simp only [circuit, Pair.words, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  rw [Nat.mod_eq_of_lt (by omega : kind % 16 * 2^8 + layer % 16 * 2^12 +
    idx1 % 4096 * 2^16 + idx2 % 32 * 2^28 + step % 128 * 2^33 < 2^40)]

def upper (a : BitVec 256) : Word :=
  (((a.extractLsb' 64 64) <<< (8 : Nat)) >>> (8 : Nat)) |||
    (rv64_remu (a.extractLsb' 128 64) 131#64 <<< (56 : Nat))

def parent (a : BitVec 256) : BitVec 128 := upper a ++ a.extractLsb' 0 64

/-- The packed register result is the 120-bit limb plus the third
word reduced modulo 131, as in `Alias29TreeHash.merkleNodeOf`. -/
theorem parent_value (a : BitVec 256) :
    (parent a).toNat = (a.extractLsb' 0 120).toNat +
      ((a.extractLsb' 128 64).toNat % 131) * 2^120 := by
  have up : (upper a).toNat = (a.extractLsb' 64 64).toNat % 2^56 +
      ((a.extractLsb' 128 64).toNat % 131) * 2^56 := by
    have q : (rv64_remu (a.extractLsb' 128 64) 131#64).toNat =
        (a.extractLsb' 128 64).toNat % 131 := rv64_remu_toNat _ _ (by decide)
    rw [upper, BitVec.toNat_or, bv_shl_shr_toNat _ _ (by decide), BitVec.toNat_shiftLeft, q,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : (a.extractLsb' 128 64).toNat % 131 * 2^56 < 2^64),
      ← Nat.shiftLeft_eq, nat_lor_eq_add_of_shift (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq]
  have low : (a.extractLsb' 0 120).toNat =
      (a.extractLsb' 0 64).toNat + ((a.extractLsb' 64 64).toNat % 2^56) * 2^64 := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      pow_zero, Nat.div_one]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 56 ≤ 64))]
    omega
  rw [parent, BitVec.toNat_append, Nat.or_comm, nat_lor_eq_add_of_shift (a.extractLsb' 0 64).isLt,
    up, low]
  omega

/-- Set x6 to 4096. Put the two high bits in the header, store eight
words, then set the source, length, destination and HASH mode. -/
def prepare : List (BitVec 32) := [
  0x00001337, 0x00189393, 0x00e3e3b3, 0x02839393, 0x00a3e3b3,
  0x00733023, 0x00b33423, 0x00c33823, 0x00d33c23, 0x02f33023, 0x03033423,
  0x02033823, 0x02033c23, 0x00030513, 0x04000593, 0x04030613, 0x00000293]

/-- Read three words at the destination in x12. REMU costs four cycles.
Retain 120 low bits, insert the reduced byte and clear the high bit. -/
def reduce : List (BitVec 32) := [
  0x00063503, 0x00863583, 0x01063303, 0x08300393, 0x02737333,
  0x00859593, 0x0085d593, 0x03831313, 0x0065e5b3, 0x00000613]

def code : List (BitVec 32) := prepare ++ [0x73] ++ reduce ++ [0x8067]

abbrev pre.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x17) (.c 1#64))
  let e1 : E := (.bin .or e0 (.reg .x14))
  let e2 : E := (.bin .sll e1 (.c 40#64))
  let e3 : E := (.bin .or e2 (.reg .x10))
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r6 := (.c 0x1000#64), r7 := e3, r10 := (.c 0x1000#64), r11 := (.c 64#64), r12 := (.c 0x1040#64) }, [(⟨none, 0x1038#64⟩, (.c 0#64)), (⟨none, 0x1030#64⟩, (.c 0#64)), (⟨none, 0x1028#64⟩, (.reg .x16)), (⟨none, 0x1020#64⟩, (.reg .x15)), (⟨none, 0x1018#64⟩, (.reg .x13)), (⟨none, 0x1010#64⟩, (.reg .x12)), (⟨none, 0x1008#64⟩, (.reg .x11)), (⟨none, 0x1000#64⟩, e3)], []⟩, (.c 0x1044#64), .endOfCode, 17, 17⟩
theorem pre : (symRun {} prepare 0x1000#64 18) = some pre.res := by rfl
abbrev post.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .remu e1 (.c 131#64))
  let e3 : E := (.bin .sll e2 (.c 56#64))
  ⟨⟨{ RegFile.init with r6 := e3, r7 := (.c 131#64), r10 := (.ld (.reg .x12)), r11 := (.bin .or (.bin .srl (.bin .sll (.ld (.bin .add (.reg .x12) (.c 8#64))) (.c 8#64)) (.c 8#64)) e3), r12 := (.c 0#64) }, [], [.valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x1028#64), .endOfCode, 10, 13⟩
theorem post : (symRun {} reduce 0x1000#64 11) = some post.res := by rfl

def clobber : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12]

theorem counts : pre.res.steps = 17 ∧ pre.res.cycles = 17 ∧
    post.res.steps = 10 ∧ post.res.cycles = 13 ∧ code.length = 29 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

#print axioms header_word
#print axioms circuit_header
#print axioms parent_value
#print axioms counts
end Alias29.U2752.PathMerge
