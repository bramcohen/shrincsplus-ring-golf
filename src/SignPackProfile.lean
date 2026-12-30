import LegacyImages2752
import VerifierImageData

/-! The signer emits four schedules for the 36 path digits. Decode
each one directly from the image and check the radix loaded in x7 at
each call against the corresponding verifier descriptor. -/
namespace Alias29.U2752.Signer.PackPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

abbrev program := (legacy2752.image .sign)

def words (pc : Word) (n : Nat) :=
  (program.code.drop ((pc.toNat - 0x1000) / 4)).take n

theorem length_words (pc : Word) (n : Nat)
    (h : (pc.toNat - 0x1000) / 4 + n ≤ 7964) : (words pc n).length = n := by
  have len : program.code.length = 7964 := Signer.code_length
  rw [words, List.length_take, List.length_drop, len, Nat.min_eq_left (by omega)]

theorem at_words (pc : Word) (n : Nat)
    (lo : 0x1000 ≤ pc.toNat) (al : pc.toNat % 4 = 0)
    (h : (pc.toNat - 0x1000) / 4 + n ≤ 7964) : CodeAt program pc (words pc n) :=
  ⟨lo, al, by rw [length_words pc n h]; omega, List.take_prefix _ _⟩

def radices (k : Fin 4) : List Nat :=
  ((Verifier.moduli k.val).map Verifier.pathRadix).reverse

def entry (k : Fin 4) : Word :=
  [0x6278, 0x63dc, 0x6540, 0x66a0].getD k.val 0

def count (k : Fin 4) : Nat := if k.val = 2 then 88 else 87

def script (k : Fin 4) := words (entry k) (count k)

def check : List (BitVec 32) → Word → Option Word → List Nat → Bool
  | [], _, _, _ => false
  | w :: ws, pc, reg, rs =>
    match decodeInstruction w with
    | some (.base (.LUI .x7 imm)) => check ws (pc+4) (some (luiVal imm)) rs
    | some (.base (.ADDI .x7 .x7 imm)) =>
      check ws (pc+4) (reg.map (· + signExtend12 imm)) rs
    | some (.base (.JAL .x31 off)) =>
      match rs with
      | [] => false
      | r::tail =>
        (pc + signExtend21 off == 0x68e4) &&
        (reg == some (BitVec.ofNat 64 r)) &&
        decide (0 < r ∧ r ≤ 8585216) &&
        check ws (pc+4) reg tail
    | some (.base (.JAL .x0 off)) =>
      (pc + signExtend21 off == 0x67fc) && ws.isEmpty && rs.isEmpty
    | _ => false

theorem bounds (k : Fin 4) :
    0x1000 ≤ (entry k).toNat ∧ (entry k).toNat % 4 = 0 ∧
    ((entry k).toNat - 0x1000) / 4 + count k ≤ 7964 ∧ count k ≤ 88 := by
  revert k
  decide +kernel

theorem found (k : Fin 4) : CodeAt program (entry k) (script k) :=
  at_words _ _ (bounds k).1 (bounds k).2.1 (bounds k).2.2.1

theorem length_radices : ∀ k, (radices k).length = 36 := by decide +kernel

theorem verified : ∀ k, check (script k) (entry k) none (radices k) = true := by
  decide +kernel

#print axioms verified
end Alias29.U2752.Signer.PackPrefix
