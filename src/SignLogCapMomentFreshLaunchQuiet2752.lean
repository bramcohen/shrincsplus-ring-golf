import SignLogCapMomentFreshLowerHard2752

namespace Alias29.U2752.LogCap.Price.FreshStageStops
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (sub)
open Signer.Scan.Attached (Layer treePC)
open Signer.Scan.Attached.Route (Request Following)
open Uniform2752.Digest (Place)
open Finset Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {D : Finset Query} (sk : SecretKey) (x : Sample D)

theorem no_abort_of_zero_block_interval {a b : ℕ}
    (op : runOpen sub sk x b) (terminal : ¬ runOpen sub sk x CYCLE_LIMIT)
    (fee : runBlocks sub sk x b = runBlocks sub sk x a)
    (outside : ∀ k : Fin 14, (runState sub sk x b).pc ≠ 0x1238 + 4 * BitVec.ofNat 64 k.val) :
    ∀ n, a ≤ n → n ≤ b → ¬ abortAt installedAbort n (runAt sub sk x n) := by
  intro n after before abort
  have opened := runOpen_down sk before op
  rcases abort with limit | closed | pc
  · exact terminal (limit ▸ opened)
  · exact closed opened
  · by_cases fits : n + 13 ≤ b
    · have earlier := runBlocks_mono sub sk x after
      have later := runBlocks_mono sub sk x fits
      have added := (scan_execution_of_pc sk opened pc).2
      omega
    · obtain ⟨k, eq⟩ := Nat.exists_eq_add_of_le before
      have small : k ≤ 13 := by omega
      have at_pc := scan_pc_of_open sk opened pc small
      rw [← eq] at at_pc
      exact outside ⟨k, Nat.lt_succ_of_le small⟩ at_pc

private theorem launch_outside_scan : ∀ k : Fin 14,
    treePC .ht2 ≠ 0x1238 + 4 * BitVec.ofNat 64 k.val := by decide +kernel

private theorem handoff_outside_scan : ∀ k : Fin 14,
    treePC .ht1 ≠ 0x1238 + 4 * BitVec.ofNat 64 k.val ∧
    treePC .ht0 ≠ 0x1238 + 4 * BitVec.ofNat 64 k.val ∧
    (0x69cc : Word) ≠ 0x1238 + 4 * BitVec.ofNat 64 k.val := by decide +kernel

theorem no_abort_before_ht2_request {a b n i j : ℕ} {old decoded : MachineState} {p : Place}
    (op : runOpen sub sk x b) (fee : runBlocks sub sk x b = runBlocks sub sk x a)
    (req : Request LogCap.extra old decoded p (2^25 - (i + 1)) (26 - (j + 1)) .ht2
      (runState sub sk x b)) (after : a ≤ n) (before : n ≤ b) :
    ¬ abortAt installedAbort n (runAt sub sk x n) := by
  refine no_abort_of_zero_block_interval sk x op (installed_run_terminal sk x) fee ?_ n after before
  intro k
  rw [req.pc]
  exact launch_outside_scan k

theorem no_abort_during_handoff {a b n i j : ℕ} {old decoded : MachineState} {p : Place} {l : Layer}
    (op : runOpen sub sk x b) (fee : runBlocks sub sk x b = runBlocks sub sk x a)
    (next : Following LogCap.extra old decoded p (2^25 - (i + 1)) (26 - (j + 1)) l
      (runState sub sk x b)) (after : a ≤ n) (before : n ≤ b) :
    ¬ abortAt installedAbort n (runAt sub sk x n) := by
  refine no_abort_of_zero_block_interval sk x op (installed_run_terminal sk x) fee ?_ n after before
  intro k
  obtain ⟨ht1, ht0, ring⟩ := handoff_outside_scan k
  cases l
  · rw [next.pc]; exact ht1
  · rw [next.pc]; exact ht0
  · rw [next.pc]; exact ring

#print axioms no_abort_of_zero_block_interval
#print axioms no_abort_before_ht2_request
#print axioms no_abort_during_handoff
end Alias29.U2752.LogCap.Price.FreshStageStops
