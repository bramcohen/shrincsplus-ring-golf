import SignLogCapIssueRoute2752
import SignLogCapMomentClosing2752
import SignLogCapMomentNextCut2752
import SignLogCapMomentTraceData2752

/-! See `docs/reduction/SignLogSkipCut2752.md`. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp Alias29.Contest RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (sub)
open SignerLog.History (im)
open Uniform2752.Digest (Mark)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Classical

variable {D : Finset Query} (sk : SecretKey) (tree : Sample D → MachineState)
    (mark : Sample D → Mark)

/-- The physical skip increments the fee by at most its scan block and keeps its payment level
whenever the next segment is live. -/
theorem physical_skip_cut {i : Nat} {j : Level} {x : Sample D}
    (live : liveAt sub sk tree mark i x = some j)
    (skip : kindAt sub sk tree mark i x = .skip) :
    feeAt sub sk tree mark (i+1) x ≤ feeAt sub sk tree mark i x + 1 ∧
      (liveAt sub sk tree mark (i+1) x = none ∨ liveAt sub sk tree mark (i+1) x = some j) := by
  let r := readyOf sub sk tree mark x
  let openAt := runOpen sub sk x
  let state := runState sub sk x
  let blocks := runBlocks sub sk x
  have curr : Cuts.status r openAt state CYCLE_LIMIT i = some j :=
    Cuts.segment_status (readyOf sub sk tree mark) (runOpen sub sk) (runState sub sk) x i j live
  obtain ⟨n,cut,time,_⟩ := Cuts.status_some curr
  have openN := (Cuts.cutAt_spec cut).2.1
  have atScan := fsAt_scanAt sub sk tree mark live
  change LogCap.ScanAt (entryOf sub sk x) (tree x) (hashOf x) (mark x)
    (fsAt sub sk tree mark i x) i j.val (state (Cuts.time r openAt state CYCLE_LIMIT i)) at atScan
  rw [time] at atScan
  have physSkip : physKind sub sk tree mark i x = .skip := by
    unfold kindAt at skip
    cases e : physKind sub sk tree mark i x <;> rw [e] at skip <;> first | rfl | cases skip
  obtain ⟨d,c,t,positive,endpoint,run,quiet⟩ := SignerLog.CapIssue.scan_skip_run atScan physSkip
  have evalMore (k : Nat) : runAt sub sk x (n+k) =
      (evalWithAnswerFn (hashOf x) (Riscv.execute im k (state n))).charge
        (runAt sub sk x n).cycles (blocks n) := by
    have split := evaluated_execute_split im (hashOf x) n (entryOf sub sk x) k
    change runAt sub sk x (n+k) = resume _ (runAt sub sk x n) at split
    rw [split, resume, if_pos openN] <;> rfl
  have finish : runAt sub sk x (n+d) = (⟨.unfinished,t,c,1⟩ : Execution).charge
      (runAt sub sk x n).cycles (blocks n) := by rw [evalMore, run]
  have endOpen : openAt (n+d) := congrArg Execution.exit finish
  have endState : state (n+d) = t := congrArg Execution.state finish
  have endBlocks : blocks (n+d) = blocks n + 1 := congrArg Execution.compressions finish
  have noEarly : ∀ m, n < m → m < n+d → m < CYCLE_LIMIT → openAt m →
      ¬ (r (i+1) j.val (state m) ∨ r (i+1) (j.val+1) (state m)) := by
    intro m hn ht _ _ hready
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn.le
    have noPC : (state (n+k)).pc ≠ 0x1238 := by
      change (runAt sub sk x (n+k)).state.pc ≠ 0x1238
      rw [evalMore, Execution.charge_state]
      exact quiet k (by omega) (by omega)
    rcases hready with ⟨_,scan⟩ | ⟨_,scan⟩ <;> exact noPC scan.pc
  have nextLive : liveAt sub sk tree mark (i+1) x = Cuts.status r openAt state CYCLE_LIMIT (i+1) := by
    change (match liveAt sub sk tree mark i x with
      | none => none
      | some _ => Cuts.status r openAt state CYCLE_LIMIT (i+1)) = _
    rw [live]
  have currFee : feeAt sub sk tree mark i x = blocks n := by
    have part := Cuts.segment_fee (L := CYCLE_LIMIT) (readyOf sub sk tree mark)
      (runOpen sub sk) (runState sub sk) (runBlocks sub sk) (runBlocks_mono sub sk) x i
    change feeAt sub sk tree mark i x = if liveAt sub sk tree mark i x = none then blocks CYCLE_LIMIT
      else Cuts.cut r openAt state CYCLE_LIMIT blocks i at part
    rw [part, live, if_neg (Option.some_ne_none _), Cuts.cut, curr, if_neg (Option.some_ne_none _), time]
  have nextFee : feeAt sub sk tree mark (i+1) x = Cuts.cut r openAt state CYCLE_LIMIT blocks (i+1) := by
    have part := Cuts.segment_fee (L := CYCLE_LIMIT) (readyOf sub sk tree mark)
      (runOpen sub sk) (runState sub sk) (runBlocks sub sk) (runBlocks_mono sub sk) x (i+1)
    change feeAt sub sk tree mark (i+1) x = if liveAt sub sk tree mark (i+1) x = none then blocks CYCLE_LIMIT
      else Cuts.cut r openAt state CYCLE_LIMIT blocks (i+1) at part
    rw [part, nextLive]
    unfold Cuts.cut
    by_cases stop : Cuts.status r openAt state CYCLE_LIMIT (i+1) = none <;> simp [stop]
  rw [currFee, nextFee, nextLive]
  by_cases late : CYCLE_LIMIT ≤ n+d
  · have absent : Cuts.status r openAt state CYCLE_LIMIT (i+1) = none := by
      cases e : Cuts.status r openAt state CYCLE_LIMIT (i+1) with
      | none => rfl
      | some j' =>
        obtain ⟨m,next,_,_⟩ := Cuts.status_some e
        have spec := Cuts.cutAt_spec next
        have after := Cuts.next_after cut (t := CYCLE_LIMIT) (fun m hn _ hm hu =>
          noEarly m hn (hm.trans_le late) hm hu) next
        exact (Nat.not_lt_of_ge after.le spec.1).elim
    refine ⟨?_, .inl absent⟩
    rw [← endBlocks]
    exact Cuts.fee_le_late (runBlocks_mono sub sk x) late
  · rcases endpoint with ready | ⟨inactive,rejectPC⟩
    · have hr : r (i+1) j.val (state (n+d)) := by rw [endState]; exact ready
      have ht : n+d < CYCLE_LIMIT := by omega
      have later : Cuts.cutAt r openAt state CYCLE_LIMIT (i+1) = some (n+d,j.val) := by
        obtain ⟨j',e⟩ := Cuts.next_at cut (by omega) ht endOpen (.inl hr) noEarly
        have other := (Cuts.cutAt_spec e).2.2
        obtain ⟨_,a⟩ := hr
        obtain ⟨_,b⟩ := other
        have eq := a.paid.symm.trans b.paid
        simpa only [← eq] using e
      have hstatus : Cuts.status r openAt state CYCLE_LIMIT (i+1) = some j := by
        unfold Cuts.status
        rw [later, dif_pos ready.active] <;> rfl
      have fee := Cuts.fee_at (comp := blocks) cut (by omega) ht endOpen (.inl hr) noEarly
        (by rw [hstatus]; exact Option.some_ne_none _)
      exact ⟨(fee.trans endBlocks).le, .inr hstatus⟩
    · have noReady : ¬ ∃ m, n < m ∧ m < CYCLE_LIMIT ∧ openAt m ∧
          (r (i+1) j.val (state m) ∨ r (i+1) (j.val+1) (state m)) := by
        rintro ⟨m,_,_,_,a | b⟩
        · exact inactive (LogCap.Ready.active a)
        · apply inactive
          have act := LogCap.Ready.active b
          unfold LogCap.Active at act ⊢
          omega
      have noneCut : Cuts.cutAt r openAt state CYCLE_LIMIT (i+1) = none := by
        unfold Cuts.cutAt
        rw [cut]
        simp only [dif_neg noReady]
      have hstatus : Cuts.status r openAt state CYCLE_LIMIT (i+1) = none := by
        unfold Cuts.status
        rw [noneCut]
      have plateau := runBlocks_eq_at_reject sk x endOpen ((congrArg MachineState.pc endState).trans rejectPC)
        (show n+d ≤ CYCLE_LIMIT by omega)
      exact ⟨by rw [Cuts.cut, if_pos hstatus, plateau, endBlocks], .inl hstatus⟩

#print axioms physical_skip_cut
end
end Alias29.U2752.LogCap.Price
