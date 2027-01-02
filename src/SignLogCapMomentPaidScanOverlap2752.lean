import SignLogCapMomentPaidLastHTMiss2752

/-! Exclude a candidate by the time of its scan instruction.
See docs/reduction/SharedPaidScanOverlap2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image sub)
open Signer.Scan (atHash)
open Uniform2752.Asked (calls)
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

variable {D : Finset Query} (sk : SecretKey) (tree : Sample D → MachineState)
    (mark : Sample D → Mark)

/-- Only the actual HASH instruction has to fall inside the scan-free interval. -/
theorem no_ready_overlapping_scan_free_prefix {x : Sample D} {a u r i j : ℕ}
    (oa : runOpen sub sk x a) (inside : a ≤ r + 12) (enough : r + 13 ≤ u)
    (off : ∀ q ∈ calls (hashOf x) (execute image (u - a) (runState sub sk x a)),
      q ∉ Set.range (SaltWire.message (entryOf sub sk x))) :
    ¬ readyOf sub sk tree mark x i j (runState sub sk x r) := by
  intro ready
  have ro := ready_run_open sk tree mark ready
  obtain ⟨_,atScan⟩ := ready
  let h := hashOf x
  let start := runState sub sk x r
  let atQuery := atHash start
  let base := runState sub sk x a
  let k := r + 12 - a
  let localRun := evalWithAnswerFn h (execute image k base)
  have scan := LogCap.call atScan
  have prep : (evalWithAnswerFn h (execute image 12 start)).exit = .unfinished ∧
      (evalWithAnswerFn h (execute image 12 start)).state = atQuery := by
    have run := scan.prep.execute 0
    rw [Nat.zero_add] at run
    rw [run, evalWithAnswerFn_map, evaluated_execute_zero]
    exact ⟨rfl,rfl⟩
  have afterPrep : runAt sub sk x (r+12) =
      (evalWithAnswerFn h (execute image 12 start)).charge
        (runAt sub sk x r).cycles (runAt sub sk x r).compressions := by
    unfold runAt
    rw [evaluated_execute_split]
    exact if_pos ro
  have queryOpen : (runAt sub sk x (r+12)).exit = .unfinished := by
    rw [afterPrep, Execution.charge_exit]
    exact prep.1
  have queryState : (runAt sub sk x (r+12)).state = atQuery := by
    rw [afterPrep, Execution.charge_state]
    exact prep.2
  have fromBase : runAt sub sk x (r+12) =
      localRun.charge (runAt sub sk x a).cycles (runAt sub sk x a).compressions := by
    change evalWithAnswerFn h (execute image (r+12) (entryOf sub sk x)) = _
    conv_lhs => rw [show r+12 = a+k by dsimp only [k]; omega, evaluated_execute_split]
    exact if_pos oa
  have localOpen : localRun.exit = .unfinished := by
    rw [fromBase, Execution.charge_exit] at queryOpen
    exact queryOpen
  have localState : localRun.state = atQuery := by
    rw [fromBase, Execution.charge_state] at queryState
    exact queryState
  let q := SaltWire.index (entryOf sub sk x) h i
  have read : q ∈ calls h (execute image 1 localRun.state) := by
    rw [localState, show 1 = 0 + 1 by decide,
      execute_hash 0 scan.atHash.op scan.atHash.mode scan.atHash.valid,
      calls_query_bind, scan.atHash.input]
    exact List.mem_cons_self ..
  have seen := calls_execute_continue image h k base 1 q localOpen read
  have mono := calls_execute_mono h image base (show k+1 ≤ u-a by dsimp only [k]; omega)
  exact off q (mono.subset seen) (index_mem_message _ _ _)

/-- The rejection clock also handles candidates whose query would be too late. -/
theorem no_ready_overlapping_reject {x : Sample D} {a u r i j : ℕ}
    (oa : runOpen sub sk x a) (inside : a ≤ r + 12) (ru : r ≤ u)
    (stop : ¬ runOpen sub sk x u ∨ (runState sub sk x u).pc = 0x136c)
    (off : ∀ q ∈ calls (hashOf x) (execute image (u - a) (runState sub sk x a)),
      q ∉ Set.range (SaltWire.message (entryOf sub sk x))) :
    ¬ readyOf sub sk tree mark x i j (runState sub sk x r) := by
  by_cases enough : r + 13 ≤ u
  · exact no_ready_overlapping_scan_free_prefix sk tree mark oa inside enough off
  · intro ready
    have stable (v : ℕ) (uv : u ≤ v) : runBlocks sub sk x v = runBlocks sub sk x u := by
      by_cases openAtEnd : runOpen sub sk x u
      · exact runBlocks_eq_at_reject sk x openAtEnd (stop.resolve_left fun h => h openAtEnd) uv
      · exact runBlocks_stable sk openAtEnd uv
    obtain ⟨before,after⟩ := ready_clock sk tree mark (ready_run_open sk tree mark ready) ready
    have one := stable (r+13) (by omega)
    have zero := stable (r+12) (by omega)
    omega

#print axioms no_ready_overlapping_scan_free_prefix
#print axioms no_ready_overlapping_reject

end Alias29.U2752.LogCap.Price
