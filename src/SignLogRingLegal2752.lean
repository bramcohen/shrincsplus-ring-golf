import SignLogRingCoverage2752
import SignLogRingCompared2752

/-! Transfer digit bounds and the initial owner index from the
normalized decode. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark)
open Stores.Menu (High)
open Stores.RingMeta (SameInputs digitAt)
open Attached.Route (height)
open RingRows.Twin (Legal)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {s t v : MachineState} {a : BitVec 256} {mark : Mark} {p : Place}

theorem legal_owner (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : High (initialState legacy2752 .sign input) v)
    (pick : Uniform2752.Digest.pick mark a = some p) (sa : Salt) (target : ℕ) :
    Legal (height p).value.toNat (ownerStart v sa a p target) := by
  constructor
  · have link : OwnerPath.height (PathWire.owner (PathWire.profile p)) = (height p).value.toNat := by
      simp only [height,PathWire.profile,Stores.profileNumber]
      split_ifs <;> rfl
    have bound := PathWire.owner_bound a (PathWire.profile p)
    rw [link] at bound
    rw [ownerStart,install_low _ _ _ _ 4368 (by decide),(pay_fields v sa pick).2,
      HT3.word,BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) bound
  · intro i hi
    have lo : (alignToDword (digitAt i)).toNat < 0x18f0 := by
      rw [alignToDword_toNat,digitAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    have before : FieldConstants (pay v sa a p) :=
      ((FieldConstants.initial input).keep high).keep fun q hq => pay_above v sa a p q (by omega)
    rw [MachineState.getByte,ownerStart,install_low _ _ _ _ _ lo]
    exact RingDigits.decoder_limit rfl before i hi

theorem legal_left {d : ℕ} (eq : SameInputs s t)
    (guard : t.getByte 5166 = s.getByte 5166) (law : Legal d t) : Legal d s := by
  refine ⟨by rw [← eq.row]; exact law.1,?_⟩
  intro i hi
  by_cases last : i = 46
  · subst i
    have e : t.getByte (digitAt 46) = s.getByte (digitAt 46) := guard
    rw [← e]
    exact law.2 _ hi
  · rw [← eq.digits i (by omega)]
    exact law.2 i hi

#print axioms legal_owner
#print axioms legal_left
end Alias29.U2752.SignerLog.Scan.TargetStages
