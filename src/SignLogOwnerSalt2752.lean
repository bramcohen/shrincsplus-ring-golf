import SignLogOwnerRing2752
import SignLogOwnerCopied2752

/-! Only the third salt word requires an extra startup frame.
The physical bound forces its value. See SignLogOwnerSlots2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Signer.PackValue (triple)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

structure SaltWords (sa : Salt) (s : MachineState) : Prop where
  lo : s.getMem 0x70000 = BitVec.ofNat 64 sa.val
  hi : s.getMem 0x70008 = BitVec.ofNat 64 (sa.val / 2^64)
  pad : s.getMem 0x70010 = 0

variable {sa : Salt} {s t v : MachineState}

theorem salt_initial (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    (initialState legacy2752 .sign input).getMem 0x70010 = 0 := by
  have base : dataBase (legacy2752.image .sign) = 0xff6000 := Signer.base_eq
  have len : (legacy2752.image .sign).data.length = 40960 := Signer.data_length
  exact initialState_sign_getMem_zero legacy2752 input 0x70010 rfl rfl (by decide)
    (by rw [base]; decide) (by rw [base,len]; decide)

private theorem installed_salt (s : MachineState) (target cursor : ℕ) (pc : Word)
    (h : SaltWords sa s) : SaltWords sa (install s target cursor pc) :=
  ⟨h.lo, h.hi, h.pad⟩

theorem salt_start (pad : v.getMem 0x70010 = 0) (sa : Salt) (a : BitVec 256)
    (p : Place) (target : ℕ) : SaltWords sa (ownerStart v sa a p target) := by
  let u := pay v sa a p
  obtain ⟨w,run,_,_,_,_,_,_,_,_,lo,hi⟩ := Stores.to_attached' (s := u) rfl rfl
  have eq : w = decode u := Stores.attached_eq' (s := u) rfl rfl run
  have clear : w.getMem 0x70010 = u.getMem 0x70010 :=
    Stores.attached_frame' (t := u) rfl rfl run _ (by unfold Stores.Unwritten Alias29.Images.Fields.Outside; decide)
  rw [ownerStart]
  apply installed_salt
  change SaltWords sa (decode u)
  rw [← eq]
  exact ⟨lo, hi, clear.trans pad⟩

theorem SaltWords.seek (salt : SaltWords sa s)
    (save : ∀ x, RingRows.InputStorage x → t.getMem x = s.getMem x) : SaltWords sa t :=
  ⟨(save 0x70000 (.inr (.inl ⟨by decide,by decide⟩))).trans salt.lo,
   (save 0x70008 (.inr (.inl ⟨by decide,by decide⟩))).trans salt.hi,
   (save 0x70010 (.inr (.inl ⟨by decide,by decide⟩))).trans salt.pad⟩

theorem SaltWords.eq (x : SaltWords sa s) (y : SaltWords sa t) :
    triple t.mem 0 = triple s.mem 0 := by
  change (t.getMem 0x70010 ++ (t.getMem 0x70008 ++ t.getMem 0x70000)) =
    (s.getMem 0x70010 ++ (s.getMem 0x70008 ++ s.getMem 0x70000))
  rw [x.pad,y.pad,x.lo,y.lo,x.hi,y.hi]

#print axioms salt_initial
#print axioms installed_salt
#print axioms salt_start
#print axioms SaltWords.seek
#print axioms SaltWords.eq
end Alias29.U2752.SignerLog.Scan.TargetStages
