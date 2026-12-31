import SignOwnerOpening
import SignPackValue

/-! Statement and proofs; built by the lead before landing.

The owner path leaves every limb of the first 144 signature fields alone. -/
namespace Alias29.U2752.SignerLog.Reader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.PackValue
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.Lower (Pairs)
set_option autoImplicit false
set_option maxRecDepth 12000

theorem owner_path_frame {l : OwnerPath.Height} {r k : Nat} {p : Pairs} {s t : MachineState}
    (out : OwnerPath.Output l r k p s t) (count : k + OwnerPath.height l = 36)
    {i : Nat} (hi : i < 144) :
    ∀ j < 3, t.mem (addr i + BitVec.ofNat 64 (8*j)) = s.mem (addr i + BitVec.ofNat 64 (8*j)) := by
  intro j hj
  have e : (addr i + BitVec.ofNat 64 (8*j)).toNat = 0x70000 + 24*i + 8*j := by
    rw [BitVec.toNat_add, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 0x70000 + 24*i < 2^64),
      Nat.mod_eq_of_lt (by omega : 8*j < 2^64)]
    exact Nat.mod_eq_of_lt (by omega)
  have := Alias29.U2752.Signer.Scan.OwnerCodec.below out count
    (addr i + BitVec.ofNat 64 (8*j)) (by rw [e]; omega)
    (by
      intro h
      have := congrArg BitVec.toNat h
      rw [e, show (0x1908 : BitVec 64).toNat = 0x1908 from rfl] at this
      omega)
  simpa [MachineState.getMem] using this

#print axioms owner_path_frame
end Alias29.U2752.SignerLog.Reader
