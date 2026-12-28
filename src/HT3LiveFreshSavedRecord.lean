import HT3LiveSavedValue
import HT3LiveSavedJoinedRecord
import HT3LaunchFourthStore2752

/-! Statement and proofs; built by the lead before landing.

A saved hash entry for a fresh tip with both children zero and modulus one leaves a complete tip record at
the slot of the earlier state. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Saved.fresh_tip_record {t u : MachineState} {a : BitVec 256} (h : TopHash.Saved t u a 0 0 1) :
    HT3.Launch.TipRecord u (TopHash.slot t) a := by
  have r := h.joined_record
  have label : (extractWord32 (u.getMem (TopHash.slot t + 24)) 0).toNat = 0 := by
    rw [r.label,Nat.mod_one]
  exact ⟨r.lo,r.hi,h.value_eq,r.left.trans (by decide),r.right.trans (by decide),label,r.twin⟩

#print axioms Saved.fresh_tip_record
end Alias29.U2752.TopHash
