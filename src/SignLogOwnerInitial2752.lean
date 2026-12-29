import SignLogOwnerDecode2752
import SignLogBootSeed2752

/-! Transport the initially empty path buffer to every normalized
owner call. The top-tree frame is needed only on this buffer. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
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

variable {v s t z u : MachineState} {h : Hash} {a : BitVec 256} {p : Place} {mark : Mark}

theorem initial_stored (input : ShrincsGolf.Input images2752.sizes .sign) (k : Fin 4) :
    Stored k (initialState images2752 .sign input) := by
  have base : dataBase (images2752.image .sign) = 0xff6000 := Signer.base_eq
  have len : (images2752.image .sign).data.length = 40960 := Signer.data_length
  have empty (x : Word) (lo : 0x70d80 ≤ x.toNat) (hi : x.toNat < 0x710e0) :
      (initialState images2752 .sign input).getMem x = 0 :=
    initialState_sign_getMem_zero images2752 input x rfl rfl (by omega)
      (by rw [base]; omega) (by rw [base,len]; decide)
  apply PathWire.stored_zero
  intro j _
  have pos : (addr (slot j)).toNat = 0x70000 + 24*(144+(slot j).val) := by
    rw [addr,HT3.word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have next : (addr (slot j)+8).toNat = (addr (slot j)).toNat + 8 := by
    rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
  exact Prod.ext (empty (addr (slot j)) (by omega) (by omega))
    (empty (addr (slot j)+8) (by omega) (by omega))

theorem first_span (before : Span z s)
    (narrow : ∀ x : Word, x.toNat < 160256 ∨ 163440 ≤ x.toNat → t.getMem x = s.getMem x)
    (seeded : Seed.Ready z h t u) : Span z (firstScan u) := by
  apply before.trans
  intro x lo _
  exact (resumed_mem u 0 x (by omega)).trans
    ((seeded.high x (by omega)).trans (narrow x (by omega)))

theorem startup_slots (input : ShrincsGolf.Input images2752.sizes .sign)
    (span : Span (initialState images2752 .sign input) v)
    (sa : Salt) (target : ℕ) (pick : Uniform2752.Digest.pick mark a = some p) :
    PathWire.SavedSlots (PathWire.profile p) (PathWire.ownerRow a (PathWire.profile p))
      (ownerStart v sa a p target) :=
  paid_slots sa target pick ((initial_stored input _).move span)
    (span.pads.zero (PathWire.initial_zero input))

#print axioms initial_stored
#print axioms first_span
#print axioms startup_slots
end Alias29.U2752.SignerLog.Scan.TargetStages
