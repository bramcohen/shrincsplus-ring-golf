import SignOpening
import SignPackValue
import SignLogReaderFields2752

/-! Statement and proofs; built by the lead before landing.

At pack entry the ring nonce field is a complete write of the selected
quarter word, since the two upper words are zero. -/
namespace Alias29.U2752.SignerLog.Reader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.PackValue
open Alias29.U2752.Signer.Scan.Reveal
set_option autoImplicit false
set_option maxRecDepth 12000

theorem quarter_write {s t : MachineState} (out : Opening.PackedInput s t)
    (z8 : s.getMem 0x70cf8 = 0) (z16 : s.getMem 0x70d00 = 0) :
    Write t.mem 138 (s.getWord32 (Opening.quarter s + 48)).toNat := by
  have e0 : addr 138 = 0x70cf0 := by decide
  have e8 : addr 138 + 8 = 0x70cf8 := by decide
  have e16 : addr 138 + 16 = 0x70d00 := by decide
  have t8 : t.getMem 0x70cf8 = 0 :=
    (out.frame 0x70cf8 (by decide) (by decide) (by decide)).trans z8
  have t16 : t.getMem 0x70d00 = 0 :=
    (out.frame 0x70d00 (by decide) (by decide) (by decide)).trans z16
  refine ⟨⟨t.mem, ?_, rfl, rfl, rfl⟩⟩
  rw [triple, e16, e8, e0]
  change (t.getMem 0x70d00 ++ (t.getMem 0x70cf8 ++ t.getMem 0x70cf0)).toNat = _
  rw [t8, t16, out.nonce]
  have lt := (s.getWord32 (Opening.quarter s + 48)).isLt
  rw [BitVec.toNat_append, BitVec.toNat_append, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega)]
  simp

#print axioms quarter_write
end Alias29.U2752.SignerLog.Reader
