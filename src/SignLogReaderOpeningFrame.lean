import SignOpening
import SignPackValue

/-! Statement and proofs; built by the lead before landing.

The final opening leaves every limb of the untouched signature fields alone. -/
namespace Alias29.U2752.SignerLog.Reader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.PackValue
set_option autoImplicit false
set_option maxRecDepth 12000

theorem opening_frame {s t : MachineState}
    (out : Alias29.U2752.Signer.Scan.Reveal.Opening.PackedInput s t)
    {i : Nat} (hi : i < 180) (n2 : i ≠ 2) (n3 : i ≠ 3) (n138 : i ≠ 138)
    (lo : i < 48 ∨ 69 ≤ i) :
    ∀ j < 3, t.mem (addr i + BitVec.ofNat 64 (8*j)) = s.mem (addr i + BitVec.ofNat 64 (8*j)) := by
  intro j hj
  have e : (addr i + BitVec.ofNat 64 (8*j)).toNat = 0x70000 + 24*i + 8*j := by
    rw [BitVec.toNat_add, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 0x70000 + 24*i < 2^64),
      Nat.mod_eq_of_lt (by omega : 8*j < 2^64)]
    exact Nat.mod_eq_of_lt (by omega)
  have := out.frame (addr i + BitVec.ofNat 64 (8*j)) (by rw [e]; omega) (by rw [e]; omega)
    (by
      intro h
      have := congrArg BitVec.toNat h
      rw [e] at this
      have h2 : (0x70cf0 : BitVec 64).toNat = 0x70cf0 := by decide
      omega)
  simpa [MachineState.getMem] using this

#print axioms opening_frame
end Alias29.U2752.SignerLog.Reader
