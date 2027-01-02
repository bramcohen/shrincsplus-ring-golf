import SignLogCapMomentPaidCanonicalLaunch2752
import SignLogCapMomentPaidA5Chain2752

/-! A canonical shared attempt with its bank cannot return to Ready at level 14.
See docs/reduction/SharedPaidA5Chain2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image sub)
open Signer.Scan (reply)
open SignerLog.Scan.TargetStages (issued)
open SignerLog.Scan.TargetStages.Retry.A5 (Paid TopBank a5_paid_stage_chain)
open Uniform2752.Asked (calls calls_pure)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4500000

private theorem issued_has_no_calls {h : Hash} {t : MachineState} (ok : issued t = true) (n : ℕ) :
    calls h (execute image n t) = [] := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold issued at ok
    split at ok
    next op =>
      obtain ⟨mode,code⟩ := of_decide_eq_true ok
      rw [execute_halt n op mode, if_pos code, calls_pure]
    · contradiction

/-- For a canonical live shared scan with its retained bank, the actual final
level attempt has no subsequent unchanged Ready, at any global fuel. -/
theorem canonical_shared_last_no_ready {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {i : ℕ} {j : Level} (live : liveAt sub sk (treeK sk) (markK sk) i x = some j)
    (last : j.val = 14) (shared : kindAt sub sk (treeK sk) (markK sk) i x = .shared)
    (bank : TopBank (cutState sub sk (treeK sk) (markK sk) i x)) :
    let c := cutTime sub sk (readyOf sub sk (treeK sk) (markK sk)) i x
    ∀ r, c ≤ r → ¬ readyOf sub sk (treeK sk) (markK sk) x (i+1) j.val (runState sub sk x r) := by
  intro c r cr
  let h := hashOf x
  let a := c + 13
  have initial := trace_cut_ready sub sk (readyOf sub sk (treeK sk) (markK sk)) i x j live
  by_cases same : r = c
  · subst r
    exact not_ready_succ initial.2.2
  have inside : a ≤ r+12 := by dsimp only [a]; omega
  have scan := fsAt_scanAt sub sk (treeK sk) (markK sk) live
  have call := LogCap.call scan
  have splitRun : runAt sub sk x a =
      (evalWithAnswerFn h (execute image 13 (runState sub sk x c))).charge
        (runAt sub sk x c).cycles (runAt sub sk x c).compressions := by
    unfold a runAt
    rw [evaluated_execute_split]
    exact if_pos initial.2.1
  have opened : runOpen sub sk x a ∧ runState sub sk x a =
      reply (runState sub sk x c) (scanReply sub sk i x) := by
    change (runAt sub sk x a).exit = .unfinished ∧ (runAt sub sk x a).state = _
    rw [splitRun, show 13 = 0+1+12 by decide, call.execute h 0]
    exact ⟨rfl,rfl⟩
  obtain ⟨paid,d,w,skEq,msgEq,hashEq,_,_,_,_,paidLevel,_,launch,tail,_⟩ :=
    canonical_shared_launch sk x live shared bank
  have entryEq : paid.entry = entryOf sub sk x := by
    unfold Paid.entry
    rw [skEq,msgEq] <;> rfl
  obtain ⟨t,qs,trace,off,stop⟩ := a5_paid_stage_chain launch (paidLevel.trans last)
  rw [hashEq] at trace
  rw [entryEq] at off
  change TimedCalls h image (reply (runState sub sk x c) (scanReply sub sk i x)) w [] at tail
  rw [← opened.2] at tail
  have path : TimedCalls h image (runState sub sk x a) t qs := tail.trans trace
  rcases stop with reject | yes
  · obtain ⟨n,endLive,endState,reads⟩ := timed_calls_after sk x opened.1 path
    have pc : (runState sub sk x (a+n)).pc = 0x136c := by rw [endState]; exact reject
    by_cases before : r ≤ a+n
    · refine no_ready_overlapping_reject sk (treeK sk) (markK sk) opened.1 inside before (.inr pc) ?_
      intro q mem
      rw [show a+n-a = n by omega,reads] at mem
      exact off q mem
    · intro ready
      have openR := ready_run_open sk (treeK sk) (markK sk) ready
      obtain ⟨beforeHash,afterHash⟩ := ready_clock sk (treeK sk) (markK sk) openR ready
      have one := runBlocks_eq_at_reject sk x endLive pc (n := r+13) (by omega)
      have zero := runBlocks_eq_at_reject sk x endLive pc (n := r+12) (by omega)
      omega
  · obtain ⟨n,_,requests⟩ := path
    let u := max (r+13) (a+n)
    have enough : r+13 ≤ u := le_max_left _ _
    have complete : a+n ≤ u := le_max_right _ _
    refine no_ready_overlapping_scan_free_prefix sk (treeK sk) (markK sk) opened.1 inside enough ?_
    intro q mem
    rw [show u-a = (u-a-n)+n by omega, requests (u-a-n), issued_has_no_calls yes,
      List.append_nil] at mem
    exact off q mem

#print axioms canonical_shared_last_no_ready

end Alias29.U2752.LogCap.Price
