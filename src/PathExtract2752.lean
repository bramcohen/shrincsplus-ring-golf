import PathMemory2752
import VerificationPathBits

/-! §3.4. Instantiate the variable-width path reader with the concrete
signature input. Both the position of the strip and its widths are
parameters. No parser success or signature validity is needed. -/

namespace Alias29.U2752.PathMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2754.Images.Format (Digits join split exactValue)
open PathSlots (address Slot offset radices digit slice capacity_bits)
set_option autoImplicit false
set_option exponentiation.threshold 22016

variable {base : Nat} {ws : List Nat} {a b : Fin 2}

/-- The low fields of an arbitrary strip, even on malformed signatures. -/
def digits (ws : List Nat) (x : BitVec ws.sum) : Digits (radices ws) :=
  split _ ⟨x.toNat, by rw [capacity_bits]; exact x.isLt⟩

private theorem correct (ws : List Nat) (x : BitVec ws.sum) :
    join _ (digits ws x) = x.toNat := exactValue _ _

/-- The local slot and its global wire index name the same low field.
Reading a minimal window agrees both with the bit slice and with
the corresponding digit of the unpacked strip. -/
theorem slot (hlen : ws.length = 36) (inside : base + ws.sum ≤ 22016)
    {s : MachineState} {x : Bytes 2752} (sig : readBuffer s 80 2752 = x) (j : Slot a b) :
    let k := (address j).val
    let pos := base + offset ws k
    let len := ws.getD k 0
    let strip := x.extractLsb' base ws.sum
    let field := (read s pos len).toNat
    pos + len ≤ 22016 ∧ pos/64 + span pos len ≤ 344 ∧
      field = slice ws k strip.toNat ∧ digit (radices ws) (digits ws strip) k = some field := by
  dsimp only
  have hk : (address j).val < ws.length := by rw [hlen]; exact (address j).isLt
  obtain ⟨fits, value⟩ := PathSlots.extract_slot hlen inside x _ (correct _ _).symm j
  refine ⟨fits, window fits, ?_, ?_⟩
  · rw [read_eq sig fits]
    rw [PathSlots.slice_join _ _ _ hk, correct] at value
    exact (Option.some.inj value).symm
  · rw [read_eq sig fits]
    exact value

/-- The verifier may have changed its registers and scratch space.
Only the aligned words intersecting this field have to agree with
the original state. -/
theorem input_slot {kg sg vf : Image} (input : Input size .verify)
    (h : vf.byteSize < MAX_PROGRAM_BYTES) (hlen : ws.length = 36)
    (inside : base + ws.sum ≤ 22016) (j : Slot a b) (s : MachineState) :
    let k := (address j).val
    let pos := base + offset ws k
    let len := ws.getD k 0
    let initial := initialState (submission kg sg vf) .verify input
    (∀ i < span pos len, word s (pos/64+i) = word initial (pos/64+i)) →
    (read s pos len).toNat = slice ws k (input.2.2.extractLsb' base ws.sum).toNat := by
  dsimp only
  intro kept
  have state := (loaded (kg := kg) (sg := sg) (vf := vf) .verify input h).inputs
  have sig := congrArg (fun z : Input size .verify => z.2.2) state
  rw [frame kept]
  exact (slot hlen inside (x := input.2.2) sig j).2.2.1

#print axioms slot
#print axioms input_slot
end Alias29.U2752.PathMemory
