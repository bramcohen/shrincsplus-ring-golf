import SignLogCapMomentPaidBankReturn2752
import SignLogCapMomentPaidBankSkip2752
import SignLogCapMomentPaidInitialBank2752
import SignLogCapMomentPaidCanonicalLast2752

/-! Retained bank invariant of the installed canonical run.
See docs/reduction/CanonicalPaidBankInduction2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image sub)
open Signer.Scan (reply)
open SignerLog.Scan.TargetStages (RecordedPermission startup)
open SignerLog.Scan.TargetStages.Retry.A5 (Paid BankFrom ScanKept PassedRange PassedHistory a5_paid_bank_return)
open Uniform2752.Asked (calls calls_map)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.Phys (selectPhys)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

/-- The paid branch reaches the actual following cut and keeps the prior bank. -/
theorem canonical_data_paid_with_calls {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {i : ℕ} {j k : Level} {p : Place}
    (live : liveAt sub sk (treeK sk) (markK sk) i x = some j)
    (next : liveAt sub sk (treeK sk) (markK sk) (i+1) x = some k)
    (sel : selectPhys (markK sk x) (fsAt sub sk (treeK sk) (markK sk) i x) (scanReply sub sk i x) = some p)
    (bank : BankFrom (treeK sk x) (cutState sub sk (treeK sk) (markK sk) i x)) :
    BankFrom (treeK sk x) (cutState sub sk (treeK sk) (markK sk) (i+1) x) ∧
      (HistoricalAt sk (treeK sk) (markK sk) i x ∧ PassedAt sk (treeK sk) (markK sk) i x →
        HistoricalAt sk (treeK sk) (markK sk) (i+1) x ∧ PassedAt sk (treeK sk) (markK sk) (i+1) x) ∧
      ScanStepCalls sk (treeK sk) (markK sk) i x := by
  let c := cutTime sub sk (readyOf sub sk (treeK sk) (markK sk)) i x
  let d := cutTime sub sk (readyOf sub sk (treeK sk) (markK sk)) (i+1) x
  let a := c + 13
  let h := hashOf x
  have first := trace_cut_ready sub sk (readyOf sub sk (treeK sk) (markK sk)) i x j live
  have second := trace_cut_ready sub sk (readyOf sub sk (treeK sk) (markK sk)) (i+1) x k next
  have cut := cutAt_of_live sk (treeK sk) (markK sk) live
  have cutNext := cutAt_of_live sk (treeK sk) (markK sk) next
  have later : c < d := Cuts.cutAt_succ cut cutNext
  have within : a ≤ d+12 := by dsimp only [a]; omega
  have scan := fsAt_scanAt sub sk (treeK sk) (markK sk) live
  have splitRun : runAt sub sk x a =
      (evalWithAnswerFn h (execute image 13 (runState sub sk x c))).charge
        (runAt sub sk x c).cycles (runAt sub sk x c).compressions := by
    unfold a runAt
    rw [evaluated_execute_split]
    exact if_pos first.2.1
  have opened : runOpen sub sk x a ∧ runState sub sk x a =
      reply (runState sub sk x c) (scanReply sub sk i x) := by
    change (runAt sub sk x a).exit = .unfinished ∧ (runAt sub sk x a).state = _
    rw [splitRun, show 13 = 0+1+12 by decide, (LogCap.call scan).execute h 0]
    exact ⟨rfl,rfl⟩
  obtain ⟨paid,w0,w,skEq,msgEq,hashEq,treeEq,markEq,fsEq,ixEq,levelEq,oldEq,launch,tail,_⟩ :=
    canonical_selected_launch sk x live sel bank.small
  have entryEq : paid.entry = entryOf sub sk x := by
    unfold Paid.entry
    rw [skEq,msgEq] <;> rfl
  have paidBank : BankFrom paid.tree paid.old := by
    rw [treeEq,oldEq]
    exact bank
  obtain ⟨t,qs,trace,off,stop⟩ := a5_paid_bank_return launch paidBank
  rw [hashEq] at trace
  rw [entryEq] at off
  change TimedCalls h image (reply (runState sub sk x c) (scanReply sub sk i x)) w [] at tail
  rw [← opened.2] at tail
  obtain ⟨n,finish,requests⟩ := tail.trans trace
  let b := a+n
  obtain ⟨openB,stateB⟩ := timed_endpoint_after sk x opened.1 finish
  rcases stop with yes | reject | ⟨f,kept,visits,passes⟩
  · exfalso
    let u := max (d+13) b
    have enough : d+13 ≤ u := le_max_left _ _
    have complete : b ≤ u := le_max_right _ _
    apply no_ready_overlapping_scan_free_prefix sk (treeK sk) (markK sk) opened.1 within enough _ second.2.2
    intro q mem
    rw [show u-a = (u-a-n)+n by dsimp only [b] at complete; omega, requests (u-a-n),
      issued_has_no_calls yes, List.append_nil] at mem
    exact off q mem
  · exfalso
    have pc : (runState sub sk x b).pc = 0x136c := by rw [stateB]; exact reject
    by_cases before : d ≤ b
    · apply no_ready_overlapping_reject sk (treeK sk) (markK sk) opened.1 within before (.inr pc) _ second.2.2
      intro q mem
      rw [show b-a = 0+n by dsimp only [b]; omega, requests 0, List.append_nil] at mem
      exact off q mem
    · obtain ⟨beforeHash,afterHash⟩ := ready_clock sk (treeK sk) (markK sk) second.2.1 second.2.2
      have one := runBlocks_eq_at_reject sk x openB pc (n := d+13) (by omega)
      have zero := runBlocks_eq_at_reject sk x openB pc (n := d+12) (by omega)
      omega
  · obtain ⟨keptScan,keptBank⟩ := kept
    rw [entryEq,treeEq,hashEq,markEq,fsEq,ixEq,levelEq] at keptScan
    rw [treeEq] at keptBank
    have readyB : readyOf sub sk (treeK sk) (markK sk) x (i+1) (j.val+1) (runState sub sk x b) := by
      rw [stateB]
      exact ⟨_,keptScan⟩
    have pad : calls h (execute image 12 t) = [] := by
      have prep := (LogCap.call keptScan).prep.execute 0
      rw [Nat.zero_add] at prep
      rw [prep, calls_map]
      rfl
    have offPad : ∀ q ∈ calls h (execute image (b+12-a) (runState sub sk x a)),
        q ∉ Set.range (SaltWire.message (entryOf sub sk x)) := by
      intro q mem
      rw [show b+12-a = 12+n by dsimp only [b]; omega,requests 12,pad,List.append_nil] at mem
      exact off q mem
    have quiet {r level : ℕ} (lo : c < r) (hi : r < b) :
        ¬ readyOf sub sk (treeK sk) (markK sk) x (i+1) level (runState sub sk x r) :=
      no_ready_overlapping_scan_free_prefix sk (treeK sk) (markK sk) opened.1
        (by dsimp only [a]; omega) (by omega) offPad
    have bd : b ≤ d := by
      by_contra no
      exact quiet later (Nat.lt_of_not_ge no) second.2.2
    have small : b < CYCLE_LIMIT := bd.trans_lt second.1
    obtain ⟨_,hit⟩ := Cuts.next_at cut (show c < b by dsimp only [b,a]; omega) small openB (.inr readyB)
      (fun _ lo hi _ _ candidate => candidate.elim (quiet lo hi) (quiet lo hi))
    have time : d = b := by
      change Cuts.time (readyOf sub sk (treeK sk) (markK sk) x) (runOpen sub sk x)
        (runState sub sk x) CYCLE_LIMIT (i+1) = b
      unfold Cuts.time
      rw [hit] <;> rfl
    have localReads : calls h (execute image n (runState sub sk x a)) = qs := by
      have eq := requests 0
      rw [Nat.zero_add] at eq
      change _ = qs ++ [] at eq
      simpa only [List.append_nil] using eq
    have paidReads : calls h (execute image (13+n) (runState sub sk x c)) =
        [scanQuery sub sk i x] ++ qs := by
      rw [scan_raw_calls scan n,← opened.2,localReads]
      rfl
    have raw := next_readAt_split sk (treeK sk) (markK sk) i x
      (show d = c+(13+n) from time.trans (by dsimp only [b,a]; omega)) first.2.1
    refine ⟨?_,?_,?_⟩
    · change BankFrom (treeK sk x) (runState sub sk x d)
      rw [time,stateB]
      exact keptBank
    · rintro ⟨old,priorPasses⟩
      have canonical := fsAt_scanAt sub sk (treeK sk) (markK sk) next
      change ScanAt (entryOf sub sk x) (treeK sk x) (hashOf x) (markK sk x)
        (fsAt sub sk (treeK sk) (markK sk) (i+1) x) (i+1) k.val (runState sub sk x d) at canonical
      rw [time,stateB] at canonical
      let history := fsAt sub sk (treeK sk) (markK sk) i x
      have laterReads : HistoricalQueries ((paid.p,f)::history) qs := by
        intro q mem
        obtain ⟨l,low,_,allowed⟩ := visits q mem
        exact .inr (.inr ⟨(paid.p,f),List.mem_cons_self,l,low,allowed⟩)
      constructor
      · unfold HistoricalAt
        rw [raw,paidReads]
        exact HistoricalQueries.transfer keptScan.both canonical.both
          (HistoricalQueries.append (HistoricalQueries.cons_record (paid.p,f) old)
            ((HistoricalQueries.scan sk x i).append laterReads))
      · let v := evalWithAnswerFn h (startup sk x.1)
        have now : PassedRange h v paid.p (SignerLog.Scan.TargetStages.failureRow f) 3 := by
          simpa only [Paid.v,skEq,msgEq,hashEq] using passes
        have new : PassedHistory h v ((paid.p,f)::history) := by
          intro g mem
          rcases List.mem_cons.mp mem with rfl | earlier
          · exact now
          · exact priorPasses g earlier
        exact PassedHistory.transfer keptScan.both canonical.both new

    · refine ⟨qs,by rw [raw,paidReads],?_⟩
      intro q mem
      obtain ⟨l,_,_,allowed⟩ := visits q mem
      exact allowed.1

theorem canonical_data_paid {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {i : ℕ} {j k : Level} {p : Place}
    (live : liveAt sub sk (treeK sk) (markK sk) i x = some j)
    (next : liveAt sub sk (treeK sk) (markK sk) (i+1) x = some k)
    (sel : selectPhys (markK sk x) (fsAt sub sk (treeK sk) (markK sk) i x) (scanReply sub sk i x) = some p)
    (bank : BankFrom (treeK sk x) (cutState sub sk (treeK sk) (markK sk) i x)) :
    BankFrom (treeK sk x) (cutState sub sk (treeK sk) (markK sk) (i+1) x) ∧
      (HistoricalAt sk (treeK sk) (markK sk) i x ∧ PassedAt sk (treeK sk) (markK sk) i x →
        HistoricalAt sk (treeK sk) (markK sk) (i+1) x ∧ PassedAt sk (treeK sk) (markK sk) (i+1) x) := by
  obtain ⟨retained,history,_⟩ := canonical_data_paid_with_calls sk x live next sel bank
  exact ⟨retained,history⟩

theorem canonical_bank_paid {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {i : ℕ} {j k : Level} {p : Place}
    (live : liveAt sub sk (treeK sk) (markK sk) i x = some j)
    (next : liveAt sub sk (treeK sk) (markK sk) (i+1) x = some k)
    (sel : selectPhys (markK sk x) (fsAt sub sk (treeK sk) (markK sk) i x) (scanReply sub sk i x) = some p)
    (bank : BankFrom (treeK sk x) (cutState sub sk (treeK sk) (markK sk) i x)) :
    BankFrom (treeK sk x) (cutState sub sk (treeK sk) (markK sk) (i+1) x) :=
  (canonical_data_paid sk x live next sel bank).1

theorem canonical_cut_data_with_scan {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {i : ℕ} {j : Level} (live : liveAt sub sk (treeK sk) (markK sk) i x = some j) :
    BankFrom (treeK sk x) (cutState sub sk (treeK sk) (markK sk) i x) ∧
      HistoricalAt sk (treeK sk) (markK sk) i x ∧ PassedAt sk (treeK sk) (markK sk) i x ∧
      BeforeScanAt sk (treeK sk) (markK sk) i x := by
  induction i generalizing j with
  | zero => exact canonical_initial_data_with_scan sk x live
  | succ i ih =>
    cases prev : liveAt sub sk (treeK sk) (markK sk) i x with
    | none =>
      change (match liveAt sub sk (treeK sk) (markK sk) i x with
        | none => none
        | some k => nextLive sub sk (readyOf sub sk (treeK sk) (markK sk)) i x k) = some j at live
      rw [prev] at live
      cases live
    | some k =>
      obtain ⟨bank,historical,passes,before⟩ := ih prev
      cases sel : selectPhys (markK sk x) (fsAt sub sk (treeK sk) (markK sk) i x) (scanReply sub sk i x) with
      | none =>
        have kind : physKind sub sk (treeK sk) (markK sk) i x = .skip :=
          (SignerLog.History.kind_skip _ _ _).mpr sel
        have skip : kindAt sub sk (treeK sk) (markK sk) i x = .skip := by simp only [kindAt,kind]
        obtain ⟨retained,queries,suffix⟩ :=
          canonical_data_skip_with_calls sk (treeK sk) (markK sk) prev live skip bank
        obtain ⟨history,passed⟩ := queries ⟨historical,passes⟩
        exact ⟨retained,history,passed,before.step suffix⟩
      | some p =>
        obtain ⟨retained,queries,suffix⟩ := canonical_data_paid_with_calls sk x prev live sel bank
        obtain ⟨history,passed⟩ := queries ⟨historical,passes⟩
        exact ⟨retained,history,passed,before.step suffix⟩

theorem canonical_cut_data {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {i : ℕ} {j : Level} (live : liveAt sub sk (treeK sk) (markK sk) i x = some j) :
    BankFrom (treeK sk x) (cutState sub sk (treeK sk) (markK sk) i x) ∧
      HistoricalAt sk (treeK sk) (markK sk) i x ∧ PassedAt sk (treeK sk) (markK sk) i x := by
  obtain ⟨bank,history,passed,_⟩ := canonical_cut_data_with_scan sk x live
  exact ⟨bank,history,passed⟩

/-- The installed scan word is unread at its actual canonical live cut. -/
theorem canonical_hunread {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {i : ℕ} {j : Level} (live : liveAt sub sk (treeK sk) (markK sk) i x = some j) :
    scanQuery sub sk i x ∉ readAt sub sk (treeK sk) (markK sk) i x := by
  have scan := fsAt_scanAt sub sk (treeK sk) (markK sk) live
  have active := scan.live.2
  have bound : i < 2^25 := by omega
  have history := (canonical_cut_data_with_scan sk x live).2.2.2
  exact scan_not_mem_before bound history

theorem canonical_cut_bank {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {i : ℕ} {j : Level} (live : liveAt sub sk (treeK sk) (markK sk) i x = some j) :
    BankFrom (treeK sk x) (cutState sub sk (treeK sk) (markK sk) i x) :=
  (canonical_cut_data sk x live).1

theorem canonical_historical_queries {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {i : ℕ} {j : Level} (live : liveAt sub sk (treeK sk) (markK sk) i x = some j) :
    HistoricalAt sk (treeK sk) (markK sk) i x :=
  (canonical_cut_data sk x live).2.1

theorem canonical_passed_history {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {i : ℕ} {j : Level} (live : liveAt sub sk (treeK sk) (markK sk) i x = some j) :
    PassedAt sk (treeK sk) (markK sk) i x :=
  (canonical_cut_data sk x live).2.2

theorem canonical_keyed_shared_last_no_ready {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {i : ℕ} {j : Level} (live : liveAt sub sk (treeK sk) (markK sk) i x = some j)
    (last : j.val = 14) (shared : kindAt sub sk (treeK sk) (markK sk) i x = .shared) :
    let c := cutTime sub sk (readyOf sub sk (treeK sk) (markK sk)) i x
    ∀ r, c ≤ r → ¬ readyOf sub sk (treeK sk) (markK sk) x (i+1) j.val (runState sub sk x r) :=
  canonical_shared_last_no_ready sk x live last shared (canonical_cut_bank sk x live).small

#print axioms canonical_bank_paid
#print axioms canonical_cut_data
#print axioms canonical_hunread
#print axioms canonical_cut_bank
#print axioms canonical_historical_queries
#print axioms canonical_passed_history
#print axioms canonical_keyed_shared_last_no_ready

end
end Alias29.U2752.LogCap.Price
