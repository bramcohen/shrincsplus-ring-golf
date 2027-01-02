import SignLogCapMomentSharedPhysicalWindows2752
import SignLogCapMomentPaidHTPassPadding2752
import ExecuteUnfinished

/-! Open entry of the installed shared tail. See docs/reduction/SharedPrefixOpenEntry2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Signer.Scan (retryExtra)
open Signer.Scan.Attached.Route (Following)
open SignerLog.Scan.TargetStages.Retry.A5
  (Paid Launch PassedRange NormalizedPass a5_matched_handoff_timed entryOfIncoming
    ht1_entry_at_handoff ht0_entry_at_handoff)
open Uniform2752.Asked (calls)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7000000

private theorem inherited_handoff_tape {paid : Paid} {d w : MachineState} {s : Fin 3}
    (launch : Launch paid d w) (passes : PassedRange paid.h paid.v paid.p s.val 3) :
    ∃ (t : MachineState) (qs : List Query), TimedCalls paid.h image w t qs ∧
      (∀ q ∈ qs, q ∉ Set.range (SaltWire.message paid.entry)) ∧
      Following retryExtra paid.old d paid.p paid.n paid.k (layerOf s) t ∧ Tables t := by
  obtain ⟨u,initial⟩ := entryOfIncoming (l := .ht2) (y := 0) (u := w) launch ⟨rfl,rfl⟩
  have eq : u = w := initial.prior
  subst u
  have hit2 : NormalizedPass paid.h paid.v paid.p .ht2 := passes .ht2 s.isLt (by decide)
  obtain ⟨u2,t2,qs2,path2,off2,tail2,ready2,next2,tabs2⟩ :=
    a5_matched_handoff_timed launch initial hit2
  by_cases high : s.val = 2
  · rw [layerOf,high]
    exact ⟨t2,qs2,path2,off2,next2,tabs2⟩
  have hit1 : NormalizedPass paid.h paid.v paid.p .ht1 := passes .ht1 (by
    have := s.isLt
    change s.val < 2
    omega) (by decide)
  obtain ⟨u1,t1,qs1,path1,off1,tail1,ready1,next1,tabs1⟩ :=
    a5_matched_handoff_timed launch (ht1_entry_at_handoff ready2 tail2) hit1
  have off21 : ∀ q ∈ qs2 ++ qs1, q ∉ Set.range (SaltWire.message paid.entry) :=
    fun q mem => (List.mem_append.mp mem).elim (off2 q) (off1 q)
  by_cases mid : s.val = 1
  · rw [layerOf,mid]
    exact ⟨t1,qs2 ++ qs1,path2.trans path1,off21,next1,tabs1⟩
  have zero : s.val = 0 := by have := s.isLt; omega
  have hit0 : NormalizedPass paid.h paid.v paid.p .ht0 := passes .ht0 (by rw [zero]; decide) (by decide)
  obtain ⟨_,t0,qs0,path0,off0,_,_,next0,tabs0⟩ :=
    a5_matched_handoff_timed launch (ht0_entry_at_handoff ready1 tail1) hit0
  rw [layerOf,zero]
  exact ⟨t0,(qs2 ++ qs1) ++ qs0,(path2.trans path1).trans path0,
    fun q mem => (List.mem_append.mp mem).elim (off21 q) (off0 q),next0,tabs0⟩

private theorem open_at_end_of_padding {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {b k : ℕ} {t : MachineState} (opened : runOpen sub sk x b)
    (state : runState sub sk x b = t)
    (pad : (evalWithAnswerFn (hashOf x) (execute image k t)).exit = .unfinished) :
    runOpen sub sk x (b+k) := by
  change (evalWithAnswerFn (hashOf x) (execute image (b+k) (entryOf sub sk x))).exit = .unfinished
  rw [evaluated_execute_split,if_pos opened,Execution.charge_exit]
  change (evalWithAnswerFn (hashOf x) (execute image k (runState sub sk x b))).exit = .unfinished
  rw [state]
  exact pad

private theorem no_reject_before_open_padding {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {r u : ℕ} (enough : r+4 ≤ u) (opened : runOpen sub sk x u) :
    (runState sub sk x r).pc ≠ 0x136c := by
  intro rejectPC
  have atR := runOpen_down sk (show r ≤ u by omega) opened
  have atFour := runOpen_down sk enough opened
  change (evalWithAnswerFn (hashOf x) (execute image (r+4) (entryOf sub sk x))).exit = .unfinished at atFour
  rw [evaluated_execute_split,if_pos atR,Execution.charge_exit] at atFour
  let t := runState sub sk x r
  let h := hashOf x
  change (evalWithAnswerFn h (execute image 4 t)).exit = .unfinished at atFour
  obtain ⟨blocks,residual⟩ := (LogCap.reject LogCap.installed.exit h t rejectPC).sound 4
  have cycles := Nat.add_le_add residual (Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES blocks)
  rw [Execution.residual_add (execute_hashCharged image h 4 t)] at cycles
  simp only [Nat.mul_zero,Nat.add_zero] at cycles
  have minimum := execute_unfinished_steps_le image h 4 t atFour
  omega

private abbrev KeyedStageEnd {D : Finset Query} (sk : SecretKey) (x : Sample D)
    (i : ℕ) (j : Level) (s : Fin 3) (r : ℕ) : Prop :=
  StageEnd (entryOf sub sk x) (treeK sk x) (hashOf x) (markK sk x) i j.val
    (layerOf s) (runState sub sk x r)

private abbrev SuccCut {D : Finset Query} (sk : SecretKey) (x : Sample D)
    (i l r : ℕ) : Prop :=
  LogCap.Cut (readyOf sub sk (treeK sk) (markK sk) x) (i+1) l (runState sub sk x r)

private theorem shared_padded_witness {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {i : ℕ} {j : Level} {s : Fin 3}
    (live : liveAt sub sk (treeK sk) (markK sk) i x = some j)
    (shared : kindAt sub sk (treeK sk) (markK sk) i x = .shared)
    (strat : stratAt sub sk (treeK sk) (markK sk) i x = s) :
    let c := cutTime sub sk (readyOf sub sk (treeK sk) (markK sk)) i x
    ∃ b, c ≤ b ∧ runOpen sub sk x b ∧ KeyedStageEnd sk x i j s b ∧
      ∀ r l, c ≤ r → r ≤ b → ¬ SuccCut sk x i l r := by
  intro c
  let a := c+13
  let h := hashOf x
  have initial := trace_cut_ready sub sk (readyOf sub sk (treeK sk) (markK sk)) i x j live
  have bank := canonical_cut_bank sk x live
  have original := fsAt_scanAt sub sk (treeK sk) (markK sk) live
  have splitRun : runAt sub sk x a =
      (evalWithAnswerFn h (execute image 13 (runState sub sk x c))).charge
        (runAt sub sk x c).cycles (runAt sub sk x c).compressions := by
    unfold a runAt
    rw [evaluated_execute_split]
    exact if_pos initial.2.1
  have opened : runOpen sub sk x a ∧ runState sub sk x a =
      Signer.Scan.reply (runState sub sk x c) (scanReply sub sk i x) := by
    change (runAt sub sk x a).exit = .unfinished ∧ (runAt sub sk x a).state = _
    rw [splitRun,show 13 = 0+1+12 by decide,(LogCap.call original).execute h 0]
    exact ⟨rfl,rfl⟩
  obtain ⟨paid,d,w,skEq,msgEq,hashEq,treeEq,markEq,histEq,ixEq,levelEq,_,launch,tail,_⟩ :=
    canonical_shared_launch sk x live shared bank.small
  have entryEq : paid.entry = entryOf sub sk x := by
    unfold Paid.entry
    rw [skEq,msgEq] <;> rfl
  have sel := paid.selected
  change Uniform2752.GiveUp.Phys.selectPhys (Signer.TopTokens.mark paid.roots) paid.fs
    (paid.h (SaltWire.index paid.entry paid.h paid.i)) = some paid.p at sel
  have picked := sel
  rw [markEq,histEq,hashEq,entryEq,ixEq] at picked
  have pass : PassedRange paid.h paid.v paid.p s.val 3 := by
    simpa only [Paid.v,skEq,msgEq,hashEq] using canonical_shared_inherits_passes sk x live picked shared strat
  obtain ⟨t,qs,path,off,next,tabs⟩ := inherited_handoff_tape launch pass
  have pad := LogCap.ht_handoff_live_padding next h (entryOf sub sk x)
  obtain ⟨k,klo,padOpen,padOff⟩ := pad
  rw [hashEq] at path
  rw [entryEq] at off
  change TimedCalls h image (Signer.Scan.reply (runState sub sk x c) (scanReply sub sk i x)) w [] at tail
  rw [← opened.2] at tail
  have full : TimedCalls h image (runState sub sk x a) t qs := by
    simpa only [List.nil_append] using tail.trans path
  obtain ⟨n,localEnd,requests⟩ := full
  let b := a+n
  obtain ⟨openB,stateB⟩ := timed_endpoint_after sk x opened.1 localEnd
  have padLive := open_at_end_of_padding sk x openB stateB padOpen
  refine ⟨b,by dsimp only [b,a]; omega,openB,?_,?_⟩
  · have scan := paid.scan
    have eq : LogCap.tailEntry paid.sk paid.m = entryOf sub sk x := entryEq
    rw [eq,treeEq,hashEq,markEq,ixEq,levelEq] at scan
    rw [entryEq,hashEq,markEq,ixEq] at sel
    simp only [Paid.n,Paid.k,ixEq,levelEq] at next
    change StageEnd (entryOf sub sk x) (treeK sk x) h (markK sk x) i j.val (layerOf s)
      (runState sub sk x b)
    rw [stateB]
    exact ⟨paid.fs,paid.old,d,paid.p,scan,sel,next,tabs⟩
  · intro r l lower upper candidate
    rcases candidate with ready | ⟨_,rejectPC⟩
    · by_cases atCut : r = c
      · subst r
        exact not_ready_succ initial.2.2 ready
      · refine no_ready_overlapping_scan_free_prefix sk (treeK sk) (markK sk) (u := b+k)
          opened.1 (by dsimp only [a]; omega) (by omega) ?_ ready
        intro q mem
        rw [show b+k-a = k+n by dsimp only [b]; omega,requests k,List.mem_append] at mem
        exact mem.elim (off q) (padOff q)
    · exact no_reject_before_open_padding sk x (show r+4 ≤ b+k by omega) padLive rejectPC

/-- The pinned prefix ends at an open designated entry and neither successor cut. -/
theorem canonical_shared_open_entry {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {i : ℕ} {j : Level} {s : Fin 3}
    (live : liveAt sub sk (treeK sk) (markK sk) i x = some j)
    (shared : kindAt sub sk (treeK sk) (markK sk) i x = .shared)
    (strat : stratAt sub sk (treeK sk) (markK sk) i x = s)
    (terminal : ¬ runOpen sub sk x CYCLE_LIMIT) :
    let t := prefTime sk (treeK sk) (markK sk) s i x
    t < CYCLE_LIMIT ∧ runOpen sub sk x t ∧ KeyedStageEnd sk x i j s t ∧
      ¬ (SuccCut sk x i j.val t ∨ SuccCut sk x i (j.val+1) t) := by
  let c := cutTime sub sk (readyOf sub sk (treeK sk) (markK sk)) i x
  obtain ⟨b,cb,openB,stageB,quiet⟩ := shared_padded_witness sk x live shared strat
  have hits : ∃ t, c ≤ t ∧ hitAt sk (treeK sk) (markK sk) s i j.val x t :=
    ⟨b,cb,.inl ⟨openB,.inl stageB⟩⟩
  unfold prefTime
  rw [live,dif_pos hits]
  have min := Nat.find_spec hits
  have before : Nat.find hits ≤ b := Nat.find_min' hits ⟨cb,.inl ⟨openB,.inl stageB⟩⟩
  have small : b < CYCLE_LIMIT := Nat.lt_of_not_ge (fun h => terminal (runOpen_down sk h openB))
  have op := runOpen_down sk before openB
  have clean : ¬ (SuccCut sk x i j.val (Nat.find hits) ∨ SuccCut sk x i (j.val+1) (Nat.find hits)) :=
    fun h => h.elim (quiet _ _ min.1 before) (quiet _ _ min.1 before)
  refine ⟨before.trans_lt small,op,?_,clean⟩
  rcases min.2 with ⟨_,stage | cut⟩ | closed
  · exact stage
  · exact (clean cut).elim
  · exact (closed op).elim

/-- The first failure test in the shared schedule is false at the installed entry. -/
theorem canonical_shared_no_initial_failure {D : Finset Query} (sk : SecretKey) (m : Message)
    (i : ℕ) (j : Level) (s : Fin 3) (r0 : (D → BitVec 256) → Prop) (g : D → BitVec 256)
    (live : liveAt sub sk (treeK sk) (markK sk) i (m,g) = some j)
    (shared : kindAt sub sk (treeK sk) (markK sk) i (m,g) = .shared)
    (strat : stratAt sub sk (treeK sk) (markK sk) i (m,g) = s)
    (terminal : ¬ runOpen sub sk (m,g) CYCLE_LIMIT) :
    let top := Top.root Top.scanFull sk
    let e0 := e0C sk top m i (treeF sk) (markF sk) s g
    ¬ FailC sk m i (treeF sk) (markF sk) j 0 e0 (runC sk top m i r0 g e0) := by
  intro top e0
  obtain ⟨fuel,opened,_,quiet⟩ := canonical_shared_open_entry sk (m,g) live shared strat terminal
  rintro (closed | cut)
  · exact closed ⟨fuel,opened⟩
  · exact quiet ((readyC_iff sk top m i r0 (treeF sk) (markF sk) j g _).mp cut)

#print axioms canonical_shared_open_entry
#print axioms canonical_shared_no_initial_failure

end
end Alias29.U2752.LogCap.Price
