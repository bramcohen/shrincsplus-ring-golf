import SignLogCapWalkTicket2752
import SignHT0Return

/-! Spend a fresh debit even if the callback stops. A returning draw
raises PAD strictly and leaves it below 14. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree count)
open Signer.Scan.Stores.OwnerOffer.Callback (drawn status refusals Done)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def pad (s : MachineState) := (s.getMem 0x18f8).toNat
def draws (s : MachineState) (a : BitVec 256) : Nat := if drawn s a then 1 else 0
def offerCost (s : MachineState) (a : BitVec 256) := 150 + 65536 * draws s a
def credit (s : MachineState) := 206 * (count s).toNat + 65536 * (14 - pad s)

variable {l : Tree} {s t : MachineState} {a : BitVec 256}

theorem debit_positive (more : count s ≠ 0) : 0 < (count s).toNat := by
  by_contra bad
  apply more
  apply BitVec.eq_of_toNat_eq
  change _ = 0
  omega

theorem debit_terminal (more : count s ≠ 0) (small : pad s < 14) :
    offerCost s a + 56 ≤ credit s := by
  have := debit_positive more
  unfold offerCost draws credit
  split <;> omega

theorem pad_resume (out : Done l s t a) (no : status s a = 0) (small : pad s < 14) :
    pad t = pad s + draws s a ∧ pad t < 14 := by
  unfold pad at *
  rw [out.pad]
  by_cases yes : drawn s a
  · rw [status,if_pos yes] at no
    split at no
    · contradiction
    next fail =>
      rw [refusals,if_pos ⟨yes,fail⟩,draws,if_pos yes]
      split at no
      next lo =>
        refine ⟨?_,lo⟩
        rw [BitVec.toNat_add_of_lt (by rw [show (1 : Word).toNat = 1 from rfl]; omega)]
        rfl
      · contradiction
  · rw [refusals,if_neg (fun z => yes z.1),draws,if_neg yes]
    exact ⟨rfl,small⟩

theorem debit_resume (out : Done l s t a) (no : status s a = 0)
    (more : count s ≠ 0) (small : pad s < 14) :
    (count t).toNat + 1 = (count s).toNat ∧
    offerCost s a + 56 + credit t = credit s := by
  have eq : (count t).toNat + 1 = (count s).toNat := by
    have := debit_positive more
    rw [out.debit,BitVec.toNat_sub_of_le (show (1 : BitVec 32) ≤ count s from this),
      show (1 : BitVec 32).toNat = 1 from rfl]
    omega
  obtain ⟨nextPad,lo⟩ := pad_resume out no small
  refine ⟨eq,?_⟩
  unfold offerCost credit
  omega

#print axioms debit_positive
#print axioms debit_terminal
#print axioms pad_resume
#print axioms debit_resume
end Alias29.U2752.LogCap.OwnerWalk
