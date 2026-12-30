import SignLogOwnerDecode2752
import SignLogOwnerOmitted2752
import SignLogOwnerSlotMove2752

/-! The omitted triples lie above the ring copy and below the path
slots. Preserve them until the owner offer, before any replacements. -/
namespace Alias29.U2752.Signer.Scan.OwnerFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages (ownerStart install_above decode_above)
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

variable {s t : MachineState}

theorem Omitted.initial (input : ShrincsGolf.Input images2752.sizes .sign) :
    Omitted (initialState images2752 .sign input) := by
  have base : dataBase (images2752.image .sign) = 0xff6000 := Signer.base_eq
  have len : (images2752.image .sign).data.length = 40960 := Signer.data_length
  intro x lo hi
  exact initialState_sign_getMem_zero images2752 input x rfl rfl (by omega)
    (by rw [base]; omega) (by rw [base,len]; decide)

theorem Omitted.owner (zero : Omitted s) (sa : Salt) (a : BitVec 256) (p : Place) (target : ℕ) :
    Omitted (ownerStart s sa a p target) := by
  apply zero.transfer
  intro x lo _
  rw [ownerStart,install_above _ _ _ _ x lo,decode_above s sa a p x lo]

theorem Omitted.seek (zero : Omitted s)
    (storage : ∀ x, RingRows.InputStorage x → t.getMem x = s.getMem x) : Omitted t :=
  zero.transfer fun x lo hi => storage x (.inr (.inr ⟨by omega,hi⟩))

theorem Omitted.menu (zero : Omitted s) (keep : Attached.Route.OwnerInputs s t) : Omitted t :=
  zero.transfer fun x lo hi => keep x (by omega)

theorem Omitted.scan (zero : Omitted s) (keep : Stores.OwnerOffer.Batch.Retains s t) : Omitted t :=
  zero.transfer fun x lo hi => keep x (by omega)

#print axioms Omitted.initial
#print axioms Omitted.owner
#print axioms Omitted.seek
#print axioms Omitted.menu
#print axioms Omitted.scan
end Alias29.U2752.Signer.Scan.OwnerFinish
