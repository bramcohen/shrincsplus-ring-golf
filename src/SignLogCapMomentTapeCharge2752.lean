import SignLogCapMomentPaidTimedPrefix2752
import SignLogCapMomentChain2752
import HonestCompressionBlocks

/-! Charge the actual timed tape through a scheduled cut.
See docs/reduction/SharedTimedTapeCharge2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Asked (calls)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem runBlocks_tape_length {D : Finset Query} (sk : SecretKey) (x : Sample D) {a k : ℕ}
    {qs : List Query} (live : runOpen sub sk x a)
    (requests : calls (hashOf x) (execute image k (runState sub sk x a)) = qs) :
    runBlocks sub sk x (a+k) = runBlocks sub sk x a + listBlocks qs := by
  unfold runBlocks runAt
  rw [split_compressions_unfinished _ _ a _ k live]
  change runBlocks sub sk x a +
    (evalWithAnswerFn (hashOf x) (execute image k (runState sub sk x a))).compressions = _
  rw [Riscv.execute_compressions,compBlocks_eq_listBlocks,requests]

theorem timed_tape_charge {D : Finset Query} (sk : SecretKey) (x : Sample D) {a : ℕ}
    {t : MachineState} {qs : List Query} (live : runOpen sub sk x a)
    (path : TimedCalls (hashOf x) image (runState sub sk x a) t qs) :
    ∃ k, runOpen sub sk x (a+k) ∧ runState sub sk x (a+k) = t ∧
      runBlocks sub sk x (a+k) = runBlocks sub sk x a + listBlocks qs := by
  obtain ⟨k,opened,state,requests⟩ := timed_calls_after sk x live path
  exact ⟨k,opened,state,runBlocks_tape_length sk x live requests⟩

/-- A scheduled stop at the end of a real tape bounds the charge to the first stop. -/
theorem first_after_tape_charge_le {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {X St : Type} (run : X → ℕ → St) (stop : ℕ → St → Prop) (g : X) {a k : ℕ}
    {qs : List Query} (live : runOpen sub sk x a)
    (requests : calls (hashOf x) (execute image k (runState sub sk x a)) = qs)
    (ends : stop (a+k) (run g (a+k))) :
    runBlocks sub sk x (Chain.firstAfter run stop a g) - runBlocks sub sk x a ≤ listBlocks qs := by
  have before : Chain.firstAfter run stop a g ≤ a+k := by
    by_contra no
    exact (Chain.firstAfter_min (run := run) (P := stop) (Nat.le_add_right a k) (Nat.lt_of_not_ge no)) ends
  have mono := runBlocks_mono sub sk x before
  rw [runBlocks_tape_length sk x live requests] at mono
  omega

#print axioms runBlocks_tape_length
#print axioms timed_tape_charge
#print axioms first_after_tape_charge_le

end
end Alias29.U2752.LogCap.Price
