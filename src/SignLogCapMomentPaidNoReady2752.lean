import SignLogCapMomentScanBoundary2752
import SignLogCapMomentSkipClock2752
import SignLogCapMomentClosing2752
import SignLogCapMomentKeyRead2752

/-! A physical call-list condition for excluding Ready before rejection.
See docs/reduction/SharedPaidNoReady2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp Alias29.Contest RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (sub)
open Uniform2752.Asked (calls)
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2800000

variable {D : Finset Query} (sk : SecretKey) (tree : Sample D → MachineState)
    (mark : Sample D → Mark)

/-- The scan query of an arbitrary Ready state, without a least-cut hypothesis. -/
theorem ready_scan_call {x : Sample D} {r i j : ℕ}
    (ready : readyOf sub sk tree mark x i j (runState sub sk x r)) :
    scanQuery sub sk i x ∈ calls (hashOf x) (execute (sub.image .sign) 13 (runState sub sk x r)) := by
  obtain ⟨_, atScan⟩ := ready
  have scan := LogCap.call atScan
  change SaltWire.index (entryOf sub sk x) (hashOf x) i ∈
    calls (hashOf x) (execute (sub.image .sign) (1 + 12) (runState sub sk x r))
  rw [scan.prep.execute 1, calls_map,
    execute_hash 0 scan.atHash.op scan.atHash.mode scan.atHash.valid,
    calls_query_bind, scan.atHash.input]
  exact List.mem_cons_self ..

/-- Thirteen further scan-free instructions rule out an unfinished Ready candidate. -/
theorem no_ready_in_scan_free_prefix {x : Sample D} {a u r i j : ℕ}
    (oa : runOpen sub sk x a) (ar : a ≤ r) (enough : r + 13 ≤ u)
    (off : ∀ q ∈ calls (hashOf x) (execute (sub.image .sign) (u - a) (runState sub sk x a)),
      q ∉ Set.range (SaltWire.message (entryOf sub sk x)))
    (op : runOpen sub sk x r) :
    ¬ readyOf sub sk tree mark x i j (runState sub sk x r) := by
  intro ready
  let h := hashOf x
  let im := sub.image .sign
  let t := runState sub sk x a
  let localRun := evalWithAnswerFn h (execute im (r - a) t)
  have splitRun : runAt sub sk x r =
      localRun.charge (runAt sub sk x a).cycles (runAt sub sk x a).compressions := by
    change evalWithAnswerFn h (execute im r (entryOf sub sk x)) = _
    conv_lhs => rw [show r = a + (r - a) by omega, evaluated_execute_split]
    exact if_pos oa
  have localOpen : localRun.exit = .unfinished := by
    change (runAt sub sk x r).exit = .unfinished at op
    rw [splitRun] at op
    exact op
  have localState : (runState sub sk x r) = localRun.state :=
    congrArg (fun e : Riscv.Execution => e.state) splitRun
  have read := ready_scan_call sk tree mark ready
  rw [localState] at read
  have seen := calls_execute_continue im h (r - a) t 13 _ localOpen read
  have pre := calls_execute_mono h im t (show r - a + 13 ≤ u - a by omega)
  exact off _ (pre.subset seen) (index_mem_message _ _ _)

/-- A paid interval ending in rejection or exit cannot contain a Ready state
if the local execution issues no message requests. -/
theorem no_ready_on_paid_interval {x : Sample D} {a u r i j : ℕ}
    (oa : runOpen sub sk x a) (ar : a ≤ r) (ru : r ≤ u)
    (stop : ¬ runOpen sub sk x u ∨ (runState sub sk x u).pc = 0x136c)
    (off : ∀ q ∈ calls (hashOf x) (execute (sub.image .sign) (u - a) (runState sub sk x a)),
      q ∉ Set.range (SaltWire.message (entryOf sub sk x)))
    (op : runOpen sub sk x r) :
    ¬ readyOf sub sk tree mark x i j (runState sub sk x r) := by
  by_cases enough : r + 13 ≤ u
  · exact no_ready_in_scan_free_prefix sk tree mark oa ar enough off op
  · intro ready
    have stable (v : ℕ) (huv : u ≤ v) : runBlocks sub sk x v = runBlocks sub sk x u := by
      by_cases openAtEnd : runOpen sub sk x u
      · exact runBlocks_eq_at_reject sk x openAtEnd (stop.resolve_left fun h => h openAtEnd) huv
      · exact runBlocks_stable sk openAtEnd huv
    have clock := (ready_clock sk tree mark op ready).2
    have one := stable (r + 13) (by omega)
    have zero := stable (r + 12) (by omega)
    have before := (ready_clock sk tree mark op ready).1
    omega

#print axioms ready_scan_call
#print axioms no_ready_in_scan_free_prefix
#print axioms no_ready_on_paid_interval

end Alias29.U2752.LogCap.Price
