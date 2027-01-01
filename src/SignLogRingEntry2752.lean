import SignLogRingBytes2752
import SignLogOwnerRing2752
import SignLogCapSeeded2752

/-! The normalized installation writes the target, refusal counter
and cursor only. Extract the remaining ring inputs from a physical
request and the matching decoded digits. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark)
open Stores.Menu (High)
open Stores.RingMeta (SameInputs capAt digitAt)
open Attached.Route (Ring)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {v s d old entry : MachineState} {sa : Salt} {a : BitVec 256}
    {p : Place} {n k : ℕ} {mark : Mark}

theorem install_low (s : MachineState) (target cursor : ℕ) (pc : Word)
    (x : Word) (lo : x.toNat < 0x18f0) : (install s target cursor pc).getMem x = s.getMem x := by
  simp only [install,MachineState.getMem_setPC,MachineState.writeWords]
  iterate 3 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd lo (by decide))]

theorem owner_seed (low : Seeded entry v) (sa : Salt) (a : BitVec 256) (p : Place) (target : ℕ) :
    Seeded entry (ownerStart v sa a p target) := by
  intro x hx
  rw [ownerStart,install_low _ _ _ _ x (by rcases hx with rfl|rfl <;> decide)]
  refine Eq.trans (Stores.attached_frame' (t := pay v sa a p) rfl rfl
    (paid_decode v sa a p).1 x ?_) ?_
  · rcases hx with rfl|rfl <;> unfold Stores.Unwritten Alias29.Images.Fields.Outside <;> decide
  · exact (show (pay v sa a p).getMem x = v.getMem x by rcases hx with rfl|rfl <;> rfl).trans (low x hx)

private theorem installed_inputs (s t : MachineState) (target cursor : ℕ) (pc : Word)
    (packed : t.getMem 4320 = s.getMem 4320)
    (bits : t.getMem 4360 = s.getMem 4360)
    (row : t.getMem 4368 = s.getMem 4368)
    (height : (install t target cursor pc).getMem 4376 = s.getMem 4376)
    (caps : ∀ i, i < 46 → (install t target cursor pc).getByte (capAt i) = s.getByte (capAt i))
    (digits : ∀ i, i < 46 → (install t target cursor pc).getByte (digitAt i) = s.getByte (digitAt i)) :
    SameInputs s (install t target cursor pc) :=
  ⟨(install_low _ _ _ _ _ (by decide : (4320 : Word).toNat < 0x18f0)).trans packed,
   (install_low _ _ _ _ _ (by decide : (4360 : Word).toNat < 0x18f0)).trans bits,
   (install_low _ _ _ _ _ (by decide : (4368 : Word).toNat < 0x18f0)).trans row,
   height, caps, digits⟩

theorem ring_inputs (ring : Ring retryExtra old d p n k s)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (oldHigh : High (initialState legacy2752 .sign input) old)
    (newHigh : High (initialState legacy2752 .sign input) v)
    (pick : Uniform2752.Digest.pick mark a = some p)
    (bits : (decode (pay v sa a p)).getMem 4360 = d.getMem 4360)
    (row : HT3.word (PathWire.ownerRow a (PathWire.profile p)) = d.getMem 4368)
    (digits : ∀ i, i < 46 →
      (decode (pay v sa a p)).getByte (digitAt i) = d.getByte (digitAt i))
    (target : ℕ) : SameInputs s (ownerStart v sa a p target) := by
  obtain ⟨args,digest⟩ := pay_args v sa a p
  have coords := Stores.decoded' (t := pay v sa a p) rfl rfl (paid_decode v sa a p).1 args pick digest
  have ht := (owner_parameters input newHigh sa a p target).2.1
  unfold ownerStart at ht ⊢
  refine installed_inputs _ _ _ _ _ (coords.packed.trans ((ring.fields 4320 (by unfold Attached.Route.Fields; decide)).trans
    ring.coords.packed).symm) (bits.trans (ring.fields 4360 (by unfold Attached.Route.Fields; decide)).symm)
    ((pay_fields v sa pick).2.trans (row.trans (ring.fields 4368 (by unfold Attached.Route.Fields; decide)).symm))
    (ht.trans ring.height.symm) ?_ ?_
  · intro i hi
    have bound : 0xff6000 ≤ (alignToDword (capAt i)).toNat := by
      rw [alignToDword_toNat,capAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [MachineState.getByte,MachineState.getByte,install_above _ _ _ _ (alignToDword (capAt i)) (by omega),
      decode_above _ _ _ _ (alignToDword (capAt i)) (by omega),newHigh _ bound,
      ring.keep _ (.inl (.inr bound)),oldHigh _ bound]
  · intro i hi
    have bound : 5120 ≤ (alignToDword (digitAt i)).toNat ∧
        (alignToDword (digitAt i)).toNat < 5168 := by
      rw [alignToDword_toNat,digitAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [MachineState.getByte,MachineState.getByte,install_low _ _ _ _ (alignToDword (digitAt i)) (by omega),
      ring.fields _ (.inr (.inl bound))]
    exact digits i hi

#print axioms install_low
#print axioms owner_seed
#print axioms installed_inputs
#print axioms ring_inputs
end Alias29.U2752.SignerLog.Scan.TargetStages
