import SignHeadStages
import SignPackValue

/-! Statement and proofs; built by the lead before landing.

A head frame keeps every limb of the salt field and of the fields 48 to 143. -/
namespace Alias29.U2752.SignerLog.Reader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.PackValue
open Alias29.U2752.Signer.Scan.Attached.Route (HeadFrame HeadWord)
set_option autoImplicit false
set_option maxRecDepth 12000

theorem head_frame {s t : MachineState} (f : HeadFrame s t) {i : Nat}
    (h : i = 0 ∨ (48 ≤ i ∧ i < 144)) :
    ∀ j < 3, t.mem (addr i + BitVec.ofNat 64 (8*j)) = s.mem (addr i + BitVec.ofNat 64 (8*j)) := by
  intro j hj
  have e : (addr i + BitVec.ofNat 64 (8*j)).toNat = 0x70000 + 24*i + 8*j := by
    rw [BitVec.toNat_add, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 0x70000 + 24*i < 2^64),
      Nat.mod_eq_of_lt (by omega : 8*j < 2^64)]
    exact Nat.mod_eq_of_lt (by omega)
  have := f (addr i + BitVec.ofNat 64 (8*j)) (by unfold HeadWord; rw [e]; omega)
  simpa [MachineState.getMem] using this

#print axioms head_frame
end Alias29.U2752.SignerLog.Reader
