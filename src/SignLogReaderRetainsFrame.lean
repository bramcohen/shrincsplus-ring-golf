import SignOwnerWinningFrame

/-! Statement and proofs; built by the lead before landing.

A batch that retains the owner inputs keeps every limb of every packed row. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem Retains.limbs {s t : MachineState} (keep : Retains s t) {i : Nat} (hi : i < 180) :
    ∀ j < 3, t.mem (PackValue.addr i + BitVec.ofNat 64 (8*j)) =
      s.mem (PackValue.addr i + BitVec.ofNat 64 (8*j)) := by
  intro j hj
  have base : (PackValue.addr i).toNat = 0x70000 + 24*i := by
    rw [PackValue.addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have off : (BitVec.ofNat 64 (8*j)).toNat = 8*j := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have h := keep (PackValue.addr i + BitVec.ofNat 64 (8*j)) (by
    right; right; left
    rw [BitVec.toNat_add,base,off,Nat.mod_eq_of_lt (by omega)]
    omega)
  simpa [MachineState.getMem] using h

#print axioms Retains.limbs
end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
