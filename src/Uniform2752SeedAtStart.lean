import Uniform2752TopExit
import Alias29ReadWords

/-! Statement and proofs; built by the lead before landing.

`SeedAtStart` (Uniform2752TopExit) proved for the real initial state, and with it `SignEntry` at the start state with no named hypothesis.

* `seedOf sk := sk.extractLsb' 128 128`: bytes 16 to 31 of the secret key (the buffer is the little-endian `bytes sk`, `Programs.bytes`: byte `i` is `sk.extractLsb' (8 * i) 8`).
* `seedAtStart sk msg : SeedAtStart sk msg (seedOf sk)`: the words at `0x10` and `0x18` of `initialState candidate .sign (sk, msg)` are `(seedOf sk).extractLsb' 0 64` and `(seedOf sk).extractLsb' 64 64`.
  The proof: `Static.seed` of `signStatic` (Alias29TreeStatic 34) gives `At s 0 (bytes sk)`; `word64` (Alias29ReadWords 33) turns the eight bytes of an aligned word into the word; `ext3` identifies the
  bytes of the two halves of `seedOf sk` with those of `sk`.
* `signEntry_start sk msg : SignEntry (seedOf sk) (initialState candidate .sign (sk, msg))`: `signEntry_initial` with `seedAtStart`.

**Joint satisfiability.** There are no new hypotheses: every statement is about the one state `initialState candidate .sign (sk, msg)` for arbitrary `sk` and `msg`, and `seedOf sk` is a function of `sk`. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
noncomputable section

/-- The seed of the secret key: its bytes 16 to 31. -/
def seedOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 128 128

/-- A byte of a half of the seed is a byte of the key. -/
theorem ext3 {n : Nat} (sk : BitVec n) (o j : Nat) (hj : j < 8) (ho : o + 64 ≤ 128) :
    ((sk.extractLsb' 128 128).extractLsb' o 64).extractLsb' (8 * j) 8 = sk.extractLsb' (128 + o + 8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : 8 * j + i < 64 := by omega
  have h2 : o + (8 * j + i) < 128 := by omega
  simp [BitVec.getLsbD_extractLsb', hi, h1, h2, Nat.add_assoc]

/-- The bytes of the key at the start state. -/
theorem start_byte (sk : SecretKey) (msg : Message) (k j : Nat) (hk : k + j < 32) :
    (initialState candidate .sign (sk, msg)).getByte (BitVec.ofNat 64 (k + j)) = sk.extractLsb' (8 * (k + j)) 8 := by
  have hat := (signStatic sk msg).seed
  have hlen : k + j < (bytes sk).length := by simp [bytes]; omega
  have h := hat (k + j) hlen
  simp only [Nat.zero_add] at h
  rw [h]
  simp [bytes]

theorem seedAtStart (sk : SecretKey) (msg : Message) : SeedAtStart sk msg (seedOf sk) := by
  unfold SeedAtStart FieldTree.SkSeedInMem
  constructor
  · refine word64 _ 16 _ (by decide) (by decide) ?_
    intro j hj
    rw [start_byte sk msg 16 j (by omega)]
    unfold seedOf
    rw [ext3 sk 0 j hj (by omega)]
    congr 1
    omega
  · refine word64 _ 24 _ (by decide) (by decide) ?_
    intro j hj
    rw [start_byte sk msg 24 j (by omega)]
    unfold seedOf
    rw [ext3 sk 64 j hj (by omega)]
    congr 1
    omega

/-- **`SignEntry` at the start state of the submission**, with no named hypothesis. -/
theorem signEntry_start (sk : SecretKey) (msg : Message) :
    Alias29.Images.Ring.SignEntry (seedOf sk) (initialState candidate .sign (sk, msg)) :=
  signEntry_initial sk msg (seedOf sk) (seedAtStart sk msg)

#print axioms ext3
#print axioms start_byte
#print axioms seedAtStart
#print axioms signEntry_start

end
end Alias29.Images.Tree
