import SignLogOwnerDecode2752
import SignLogOwnerOmitMove2752
namespace Alias29.U2752.SignerLog.Scan.TargetStages
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark)
open PathWire (Span Stored ZeroPads slot addr words)
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 1600000

variable {v : MachineState} {a : BitVec 256} {p : Place} {mark : Mark}

theorem initial_stored (input : ShrincsGolf.Input legacy2752.sizes .sign) (k : Fin 4) :
    Stored k (initialState legacy2752 .sign input) := by
  have base : dataBase (legacy2752.image .sign) = 0xff6000 := Signer.base_eq
  have len : (legacy2752.image .sign).data.length = 40960 := Signer.data_length
  have empty (x : Word) (lo : 0x70d80 ≤ x.toNat) (hi : x.toNat < 0x710e0) :
      (initialState legacy2752 .sign input).getMem x = 0 :=
    initialState_sign_getMem_zero legacy2752 input x rfl rfl (by omega)
      (by rw [base]; omega) (by rw [base,len]; decide)
  apply PathWire.stored_zero
  intro j _
  have pos : (PathWire.addr (slot j)).toNat = 0x70000 + 24*(144+(slot j).val) := by
    rw [PathWire.addr,HT3.word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have next : (PathWire.addr (slot j)+8).toNat = (PathWire.addr (slot j)).toNat + 8 := by
    rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
  exact Prod.ext (empty (PathWire.addr (slot j)) (by omega) (by omega))
    (empty (PathWire.addr (slot j)+8) (by omega) (by omega))

theorem startup_slots (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (span : Span (initialState legacy2752 .sign input) v)
    (sa : Salt) (target : ℕ) (pick : Uniform2752.Digest.pick mark a = some p) :
    PathWire.SavedSlots (PathWire.profile p) (PathWire.ownerRow a (PathWire.profile p))
      (ownerStart v sa a p target) :=
  paid_slots sa target pick ((initial_stored input _).move span)
    (span.pads.zero (PathWire.initial_zero input))
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Mark Place)
open OwnerFinish (Omitted)
open PathWire (SavedSlots profile ownerRow)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

structure Buffers (k : Fin 4) (r : ℕ) (s : MachineState) : Prop where
  path : SavedSlots k r s
  empty : Omitted s

variable {v : MachineState} {mark : Mark}
    {a : BitVec 256} {p : Place} {s t : MachineState} {k : Fin 4} {r : ℕ}

theorem startup_buffers (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (keep : ∀ x : Word, 0x70678 ≤ x.toNat → x.toNat < 0x710e0 →
      v.getMem x = (initialState legacy2752 .sign input).getMem x)
    (sa : Salt) (target : ℕ) (pick : Uniform2752.Digest.pick mark a = some p) :
    Buffers (profile p) (ownerRow a (profile p)) (ownerStart v sa a p target) := by
  have span : PathWire.Span (initialState legacy2752 .sign input) v :=
    fun x lo hi => keep x (by omega) hi
  have zero : Omitted v :=
    (Omitted.initial input).transfer fun x lo hi => keep x lo (by omega)
  exact ⟨startup_slots input span sa target pick,zero.owner sa a p target⟩

theorem Buffers.seek (f : Buffers k r s) {height : Stores.Owner.Height}
    (ready : Stores.Menu.AtSeek height s t)
    (storage : ∀ x, RingRows.InputStorage x → t.getMem x = s.getMem x) :
    Buffers k r t := ⟨f.path.seek ready storage,f.empty.seek storage⟩

theorem Buffers.menu (f : Buffers k r s) (keep : Attached.Route.OwnerInputs s t) :
    Buffers k r t := ⟨f.path.menu keep,f.empty.menu keep⟩

theorem Buffers.scan (f : Buffers k r s) (keep : Stores.OwnerOffer.Batch.Retains s t) :
    Buffers k r t := ⟨f.path.scan keep,f.empty.scan keep⟩
end
end Alias29.U2752.SignerLog.Scan.TargetStages
