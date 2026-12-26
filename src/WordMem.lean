import Alias29Rv

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart; main has `Alias29ReadWords.word32` for reading a word out of
bytes but no lemma on a 32-bit store followed by a 32-bit load).
Memory is stored as 64-bit doublewords; a 32-bit load or store (`getWord32`, `setWord32`)
reads or splices half of the doubleword at the aligned address.
* `byteOffset_lt_8`: the byte offset in a doubleword is below 8.
* `getWord32_eq`, `setWord32_eq`: the definitions restated (riscv-zkvm Basic 330-349).
* `extractWord32_replaceWord32_same`: splicing half `p` and reading half `p` gives the value.
* `extractWord32_replaceWord32_other`: splicing half `p` of a doubleword leaves the other
  half `q ≠ p` unchanged (`p, q < 2`).
* `getWord32_setWord32_same`: after `setWord32 a v` the word at `a` is `v` (any address).
* `getWord32_setWord32_ne`: for 4-aligned `a ≠ a'`, the word at `a'` is unchanged.
The hypotheses are jointly satisfiable: e.g. `a = 0x6000`, `a' = 0x6004`. -/

namespace Alias29.U2752.WordMem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

theorem byteOffset_lt_8 (addr : Word) : byteOffset addr < 8 := by
  rw [byteOffset_eq]
  exact Nat.mod_lt _ (by decide)

theorem getWord32_eq (s : MachineState) (addr : Word) :
    s.getWord32 addr = extractWord32 (s.getMem (alignToDword addr)) ((byteOffset addr) / 4) := rfl

theorem setWord32_eq (s : MachineState) (addr : Word) (v : BitVec 32) :
    s.setWord32 addr v = s.setMem (alignToDword addr)
      (replaceWord32 (s.getMem (alignToDword addr)) ((byteOffset addr) / 4) v) := rfl

theorem extractWord32_replaceWord32_same (w : Word) (v : BitVec 32) :
    extractWord32 (replaceWord32 w 0 v) 0 = v ∧ extractWord32 (replaceWord32 w 1 v) 1 = v := by
  constructor
  · simp only [extractWord32, replaceWord32]
    ext i hi
    simp [BitVec.truncate, BitVec.zeroExtend]
    try (interval_cases i <;> simp_all)
  · simp only [extractWord32, replaceWord32]
    ext i hi
    simp [BitVec.truncate, BitVec.zeroExtend]
    try (interval_cases i <;> simp_all)

theorem extractWord32_replaceWord32_other (w : Word) (v : BitVec 32) :
    extractWord32 (replaceWord32 w 0 v) 1 = extractWord32 w 1 ∧
    extractWord32 (replaceWord32 w 1 v) 0 = extractWord32 w 0 := by
  constructor
  · simp only [extractWord32, replaceWord32]
    ext i hi
    simp [BitVec.truncate, BitVec.zeroExtend]
    try (interval_cases i <;> simp_all)
  · simp only [extractWord32, replaceWord32]
    ext i hi
    simp [BitVec.truncate, BitVec.zeroExtend]
    try (interval_cases i <;> simp_all)

theorem getWord32_setWord32_same (s : MachineState) (a : Word) (v : BitVec 32) :
    (s.setWord32 a v).getWord32 a = v := by
  rw [getWord32_eq, setWord32_eq, MachineState.getMem_setMem_eq]
  have b1 := byteOffset_lt_8 (addr := a)
  have key := extractWord32_replaceWord32_same (s.getMem (alignToDword a)) v
  rcases (by omega : byteOffset a / 4 = 0 ∨ byteOffset a / 4 = 1) with e1 | e1 <;> rw [e1]
  · exact key.1
  · exact key.2

theorem getWord32_setWord32_ne (s : MachineState) (a a' : Word) (v : BitVec 32)
    (ha : a.toNat % 4 = 0) (ha' : a'.toNat % 4 = 0) (h : a ≠ a') :
    (s.setWord32 a v).getWord32 a' = s.getWord32 a' := by
  rw [getWord32_eq, getWord32_eq, setWord32_eq]
  by_cases hd : alignToDword a' = alignToDword a
  · have hn := congrArg BitVec.toNat hd
    rw [alignToDword_toNat, alignToDword_toNat] at hn
    have hp : byteOffset a / 4 ≠ byteOffset a' / 4 := by
      intro hp
      rw [byteOffset_eq, byteOffset_eq] at hp
      apply h
      apply BitVec.eq_of_toNat_eq
      omega
    rw [hd, MachineState.getMem_setMem_eq]
    have b1 := byteOffset_lt_8 (addr := a)
    have b2 := byteOffset_lt_8 (addr := a')
    have key := extractWord32_replaceWord32_other (s.getMem (alignToDword a)) v
    rcases (by omega : byteOffset a / 4 = 0 ∨ byteOffset a / 4 = 1) with e1 | e1 <;>
      rcases (by omega : byteOffset a' / 4 = 0 ∨ byteOffset a' / 4 = 1) with e2 | e2 <;>
      rw [e1, e2] <;>
      first | exact absurd (e1.trans e2.symm) hp | exact key.1 | exact key.2
  · rw [MachineState.getMem_setMem_ne hd]

#print axioms extractWord32_replaceWord32_same
#print axioms extractWord32_replaceWord32_other
#print axioms getWord32_setWord32_same
#print axioms getWord32_setWord32_ne
end Alias29.U2752.WordMem
