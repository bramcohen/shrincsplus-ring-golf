import SignLogCapMomentSharedObservation2752
import SignLogCapMomentPaidBankInduction2752

/-! Native candidates and raw prefix provenance for the scheduled shared stage clock.
See docs/reduction/SharedStageObservationFootprint2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open SignerLog.Scan.TargetStages (addr permitted SharedRowHistory startup)
open Alias29.U2752.MaskClasses (row2752)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open SignerLog.Scan.TargetStages.Retry.A5
  (Paid Launch BankFrom Entry nextReady a5_matched_handoff_aligned a5_lower_failure_timed entryOfIncoming
    ht1_entry_at_handoff ht0_entry_at_handoff PassedRange inherited_shared_passes)
open Signer.Scan.Attached (Layer revealSteps advanceCost)
open Alias29.U2752.LogHeap.Logical.Traverse (heapAllowed judgeIndex)
open Uniform2752.Asked (calls)
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.Phys (selectPhys)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

private structure OnKeyedCut {D : Finset Query} (sk : SecretKey) (x : Sample D)
    (i : ℕ) (j : Level) (paid : Paid) : Prop where
  entry : paid.entry = entryOf sub sk x
  hash : paid.h = hashOf x
  tree : paid.tree = treeK sk x
  mark : Signer.TopTokens.mark paid.roots = markK sk x
  index : paid.i = i
  level : paid.j = j.val

private abbrev RawHistory {D : Finset Query} (sk : SecretKey) (x : Sample D)
    (i : ℕ) (p : Place) (r a : ℕ) : Prop :=
  SharedRowHistory (fsAt sub sk (treeK sk) (markK sk) i x) p r
    (calls (hashOf x) (execute image a (entryOf sub sk x)))

private theorem RawHistory.lower {D : Finset Query} {sk : SecretKey} {x : Sample D}
    {i : ℕ} {p : Place} {r r' a : ℕ} (old : RawHistory sk x i p r a) (le : r' ≤ r) :
    RawHistory sk x i p r' a := by
  intro q mem
  rcases old q mem with message | common | historical | ⟨row,high,allowed⟩
  · exact .inl message
  · exact .inr (.inl common)
  · exact .inr (.inr (.inl historical))
  · exact .inr (.inr (.inr ⟨row,le.trans_lt high,allowed⟩))

private theorem raw_after_timed {D : Finset Query} {sk : SecretKey} {x : Sample D}
    {a : ℕ} {t : MachineState} {qs : List Query} (live : runOpen sub sk x a)
    (tail : TimedCalls (hashOf x) image (runState sub sk x a) t qs) :
    ∃ b, a ≤ b ∧ runOpen sub sk x b ∧ runState sub sk x b = t ∧
      calls (hashOf x) (execute image b (entryOf sub sk x)) =
        calls (hashOf x) (execute image a (entryOf sub sk x)) ++ qs := by
  obtain ⟨n,opened,state,trace⟩ := timed_calls_after sk x live tail
  refine ⟨a+n,Nat.le_add_right _ _,opened,state,?_⟩
  rw [Nat.add_comm a n,SignFloor.ordered_split image (hashOf x) a (entryOf sub sk x) live n]
  rw [trace]

private theorem raw_higher_after {D : Finset Query} {sk : SecretKey} {x : Sample D}
    {i a : ℕ} {p : Place} {r l : ℕ} {t : MachineState} {qs : List Query}
    (live : runOpen sub sk x a) (prior : RawHistory sk x i p l a) (higher : r < l)
    (tail : TimedCalls (hashOf x) image (runState sub sk x a) t qs)
    (allowed : ∀ q ∈ qs, permitted (addr l p) q) :
    ∃ b, a ≤ b ∧ runOpen sub sk x b ∧ runState sub sk x b = t ∧ RawHistory sk x i p r b := by
  obtain ⟨b,after,openB,state,trace⟩ := raw_after_timed live tail
  refine ⟨b,after,openB,state,?_⟩
  intro q mem
  rw [trace] at mem
  rcases List.mem_append.mp mem with old | new
  · exact (RawHistory.lower prior higher.le) q old
  · exact .inr (.inr (.inr ⟨l,higher,allowed q new⟩))

private abbrev FollowingCut {D : Finset Query} (sk : SecretKey) (x : Sample D)
    (i : ℕ) (j : Level) (b : ℕ) : Prop :=
  LogCap.Cut (readyOf sub sk (treeK sk) (markK sk) x) (i+1) (j.val+1) (runState sub sk x b)

private theorem move_cut_window {D : Finset Query} {sk : SecretKey} {x : Sample D}
    {i b : ℕ} {j : Level} {p : Place} {r r' : Fin 3}
    (window : SharedObservedWindow sk i j x p r b)
    (cut : FollowingCut sk x i j b) (le : r'.val ≤ r.val) :
    SharedObservedWindow sk i j x p r' b :=
  ⟨window.1,.inr cut,RawHistory.lower window.2.2 le⟩

private theorem lower_physical_window {D : Finset Query} {sk : SecretKey} {x : Sample D}
    {i a : ℕ} {j : Level} {paid : Paid} {d w u v : MachineState} {l : Layer} {y : ℕ}
    (keyed : OnKeyedCut sk x i j paid) (bank : BankFrom paid.tree paid.old)
    (launch : Launch paid d w) (entry : Entry paid d w l y u v)
    (live : runOpen sub sk x a) (start : runState sub sk x a = v)
    (prior : RawHistory sk x i paid.p (judgeIndex l) a) (r : Fin 3)
    (row : layerOf r = l) (higher : r.val < judgeIndex l) :
    ∃ b, a ≤ b ∧ SharedObservedWindow sk i j x paid.p r b ∧
      ((∃ s t, runState sub sk x b = t ∧
        Prefix image paid.h (SignerLog.Scan.PathWindow.nextStop l)
          s t (revealSteps l + advanceCost l) ∧
        nextReady paid d w l
          (SignerLog.Scan.TargetStages.readTarget (evalWithAnswerFn paid.h
            (SignerLog.Scan.TargetStages.run paid.v l y
              (SignerLog.Scan.TargetStages.Retry.A5.chosenAt paid.p l))).1) s) ∨
        FollowingCut sk x i j b) := by
  by_cases hit : (evalWithAnswerFn paid.h (SignerLog.Scan.TargetStages.run paid.v l y
      (SignerLog.Scan.TargetStages.Retry.A5.baseAt paid.p l))).1.pc =
        SignerLog.Scan.TargetStages.successPC l
  · obtain ⟨_,s,t,qs,_,allowed,tape,_,suffix,ready,following,tables⟩ :=
      a5_matched_handoff_aligned launch entry hit
    rw [keyed.hash,← start] at tape
    obtain ⟨b,after,opened,state,reads⟩ := raw_higher_after live prior higher tape allowed
    refine ⟨b,after,⟨opened,.inl ?_,reads⟩,.inl ⟨s,t,state,suffix,ready⟩⟩
    have scan := paid.scan
    have selected := paid.selected
    have entryEq : LogCap.tailEntry paid.sk paid.m = entryOf sub sk x := keyed.entry
    rw [entryEq,keyed.tree,keyed.hash,keyed.mark,keyed.index,keyed.level] at scan
    simp only [Paid.n,Paid.k,keyed.index,keyed.level] at following
    change StageEnd (entryOf sub sk x) (treeK sk x) (hashOf x) (markK sk x) i j.val
      (layerOf r) (runState sub sk x b)
    rw [row,state]
    refine ⟨paid.fs,paid.old,d,paid.p,scan,?_,following,tables⟩
    unfold LogCap.answer at selected
    rw [entryEq,keyed.hash,keyed.mark,keyed.index] at selected
    exact selected
  · obtain ⟨s,qs,tape,allowed,_,failed⟩ := a5_lower_failure_timed launch entry hit
    obtain ⟨t,steps,closed⟩ := failed.finish bank
    have full : TimedCalls paid.h image v t qs := by
      simpa only [List.append_nil] using tape.trans steps
    rw [keyed.hash,← start] at full
    obtain ⟨b,after,opened,state,reads⟩ := raw_higher_after live prior higher full allowed
    have cut : FollowingCut sk x i j b := by
      unfold FollowingCut
      rw [state]
      rcases closed with ⟨inactive,reject⟩ | kept
      · rw [keyed.index,keyed.level] at inactive
        exact .inr ⟨inactive,reject⟩
      · have scan := kept.1
        have entryEq : LogCap.tailEntry paid.sk paid.m = entryOf sub sk x := keyed.entry
        rw [entryEq,keyed.tree,keyed.hash,keyed.mark,keyed.index,keyed.level] at scan
        exact .inl ⟨_,scan⟩
    exact ⟨b,after,⟨opened,.inr cut,reads⟩,.inr cut⟩


private theorem assemble_windows {D : Finset Query} {sk : SecretKey} {x : Sample D}
    {i : ℕ} {j : Level} {p : Place} {b0 b1 b2 : ℕ}
    (first : cutTime sub sk (readyOf sub sk (treeK sk) (markK sk)) i x ≤ b2)
    (from2 : b2 ≤ b1) (from1 : b1 ≤ b0)
    (w0 : SharedObservedWindow sk i j x p 0 b0) (w1 : SharedObservedWindow sk i j x p 1 b1)
    (w2 : SharedObservedWindow sk i j x p 2 b2) :
    ∃ b : Fin 3 → ℕ, Antitone b ∧
      (∀ r, cutTime sub sk (readyOf sub sk (treeK sk) (markK sk)) i x ≤ b r) ∧
      (∀ r, SharedObservedWindow sk i j x p r (b r)) := by
  let pick := fun r : Fin 3 => match r.val with
    | 0 => b0
    | 1 => b1
    | _ => b2
  refine ⟨pick,?_,?_,?_⟩
  · intro r t h
    obtain ⟨r,hr⟩ := r
    obtain ⟨t,ht⟩ := t
    change r ≤ t at h
    interval_cases r <;> interval_cases t <;> dsimp [pick] <;> omega
  · rintro ⟨r,hr⟩
    interval_cases r <;> dsimp [pick] <;> omega
  · rintro ⟨r,hr⟩
    interval_cases r
    · exact w0
    · exact w1
    · exact w2

theorem canonical_shared_physical_windows {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {i : ℕ} {j : Level} (live : liveAt sub sk (treeK sk) (markK sk) i x = some j)
    (shared : kindAt sub sk (treeK sk) (markK sk) i x = .shared) :
    ∃ (p : Place) (b : Fin 3 → ℕ),
      selectPhys (markK sk x) (fsAt sub sk (treeK sk) (markK sk) i x) (scanReply sub sk i x) = some p ∧
      Antitone b ∧ (∀ r, cutTime sub sk (readyOf sub sk (treeK sk) (markK sk)) i x ≤ b r) ∧
      (∀ r, SharedObservedWindow sk i j x p r (b r)) := by
  obtain ⟨bank,history,_⟩ := canonical_cut_data sk x live
  let c := cutTime sub sk (readyOf sub sk (treeK sk) (markK sk)) i x
  have openC := (trace_cut_ready sub sk (readyOf sub sk (treeK sk) (markK sk)) i x j live).2.1
  obtain ⟨paid,d,w,skEq,msgEq,hashEq,treeEq,markEq,histEq,ixEq,nEq,oldEq,launch,_,trace⟩ :=
    canonical_shared_launch sk x live shared bank.small
  have entryEq : paid.entry = entryOf sub sk x := by
    unfold Paid.entry
    rw [skEq,msgEq] <;> rfl
  have keyed : OnKeyedCut sk x i j paid :=
    ⟨entryEq,hashEq,treeEq,markEq,ixEq,nEq⟩
  have picked : selectPhys (markK sk x) (fsAt sub sk (treeK sk) (markK sk) i x)
      (scanReply sub sk i x) = some paid.p := by
    have sel := paid.selected
    change selectPhys (Signer.TopTokens.mark paid.roots) paid.fs
      (paid.h (SaltWire.index paid.entry paid.h paid.i)) = some paid.p at sel
    rw [markEq,histEq,hashEq,entryEq,ixEq] at sel
    exact sel
  refine ⟨paid.p,?_⟩
  have oldBank : BankFrom paid.tree paid.old := by
    rw [treeEq,oldEq]
    exact bank
  obtain ⟨a,forward,openA,stateA,reads⟩ := raw_after_timed openC trace
  have atLaunch : RawHistory sk x i paid.p 3 a := by
    intro q mem
    rw [reads] at mem
    rcases List.mem_append.mp mem with old | one
    · rcases history q old with message | common | ⟨f,older,l,_,allowed⟩
      · exact .inl message
      · exact .inr (.inl common)
      · exact .inr (.inr (.inl ⟨f,older,l,allowed⟩))
    · rw [List.mem_singleton] at one
      subst q
      obtain ⟨sa,eq⟩ := index_mem_message (entryOf sub sk x) (hashOf x) i
      apply Or.inl
      unfold scanQuery
      rw [← eq]
      exact BitVec.eq_of_toNat_eq (Uniform2752.GiveUp.LogRows.message_tag _ _)
  obtain ⟨u,initial⟩ := entryOfIncoming (l := .ht2) (y := 0) (u := w) launch ⟨rfl,rfl⟩
  have same : u = w := initial.prior
  subst u
  obtain ⟨b2,forward2,window2,after2⟩ :=
    lower_physical_window keyed oldBank launch initial openA stateA atLaunch 2 rfl (by decide)
  have c2 : c ≤ b2 := forward.trans forward2
  rcases after2 with ⟨u2,t2,at2,tail2,ready2⟩ | early2
  · obtain ⟨b1,forward1,window1,after1⟩ :=
      lower_physical_window keyed oldBank launch (ht1_entry_at_handoff ready2 tail2)
        window2.1 at2 window2.2.2 1 rfl (by decide)
    rcases after1 with ⟨u1,t1,at1,tail1,ready1⟩ | early1
    · obtain ⟨b0,forward0,window0,_⟩ :=
        lower_physical_window keyed oldBank launch (ht0_entry_at_handoff ready1 tail1)
          window1.1 at1 window1.2.2 0 rfl (by decide)
      obtain ⟨b,anti,above,windows⟩ := assemble_windows c2 forward1 forward0 window0 window1 window2
      exact ⟨b,picked,anti,above,windows⟩
    · have window0 := move_cut_window (r' := 0) window1 early1 (by decide)
      obtain ⟨b,anti,above,windows⟩ := assemble_windows c2 forward1 le_rfl window0 window1 window2
      exact ⟨b,picked,anti,above,windows⟩
  · have window1 := move_cut_window (r' := 1) window2 early2 (by decide)
    have window0 := move_cut_window (r' := 0) window2 early2 (by decide)
    obtain ⟨b,anti,above,windows⟩ := assemble_windows c2 le_rfl le_rfl window0 window1 window2
    exact ⟨b,picked,anti,above,windows⟩

private theorem selected_shared_stratum {D : Finset Query} (sk : SecretKey) (x : Sample D)
    (i : ℕ) (s : Fin 3) (p : Place)
    (selected : selectPhys (markK sk x) (fsAt sub sk (treeK sk) (markK sk) i x)
      (scanReply sub sk i x) = some p)
    (shared : kindAt sub sk (treeK sk) (markK sk) i x = .shared)
    (strat : stratAt sub sk (treeK sk) (markK sk) i x = s) :
    Uniform2752.PhysSelect.stratum (fsAt sub sk (treeK sk) (markK sk) i x) p = some s.val := by
  obtain ⟨pick,no⟩ := Uniform2752.GiveUp.Phys.selectPhys_some selected
  have kind : physKind sub sk (treeK sk) (markK sk) i x =
      Uniform2752.PhysSelect.kindOf (fsAt sub sk (treeK sk) (markK sk) i x) p := by
    unfold physKind Uniform2752.PhysSelect.kind
    rw [pick]
  cases found : Uniform2752.PhysSelect.stratum (fsAt sub sk (treeK sk) (markK sk) i x) p with
  | none =>
    unfold kindAt at shared
    rw [kind] at shared
    simp only [Uniform2752.PhysSelect.kindOf,if_neg no,found] at shared
    cases shared
  | some k =>
    have small : k < 3 := by
      unfold Uniform2752.PhysSelect.stratum at found
      split at found
      next =>
        have e := Option.some.inj found
        omega
      next =>
        split at found
        next =>
          have e := Option.some.inj found
          omega
        next =>
          split at found
          next =>
            have e := Option.some.inj found
            omega
          next => cases found
    unfold stratAt at strat
    rw [kind] at strat
    simp only [Uniform2752.PhysSelect.kindOf,if_neg no,found,dif_pos small] at strat
    exact congrArg (fun r : Fin 3 => some r.val) strat

/-- A selected shared place inherits every normalized pass above its stratum. -/
theorem canonical_shared_inherits_passes {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {i : ℕ} {j : Level} {s : Fin 3} {p : Place}
    (live : liveAt sub sk (treeK sk) (markK sk) i x = some j)
    (selected : selectPhys (markK sk x) (fsAt sub sk (treeK sk) (markK sk) i x)
      (scanReply sub sk i x) = some p)
    (shared : kindAt sub sk (treeK sk) (markK sk) i x = .shared)
    (strat : stratAt sub sk (treeK sk) (markK sk) i x = s) :
    PassedRange (hashOf x) (evalWithAnswerFn (hashOf x) (startup sk x.1)) p s.val 3 :=
  inherited_shared_passes (canonical_passed_history sk x live)
    (Uniform2752.GiveUp.Phys.selectPhys_some selected).2
    (selected_shared_stratum sk x i s p selected shared strat)

/-- Row-specific requests at a reached keyed stage are unread relative to its observation. -/
theorem canonical_shared_row_not_observed {D : Finset Query} (sk : SecretKey) (m : Message)
    (i : ℕ) (j : Level) (s : Fin 3) (r0 : (D → BitVec 256) → Prop) (g : D → BitVec 256)
    (n : ℕ) (hn : n ≤ s.val)
    (live : liveAt sub sk (treeK sk) (markK sk) i (m,g) = some j)
    (shared : kindAt sub sk (treeK sk) (markK sk) i (m,g) = .shared)
    (strat : stratAt sub sk (treeK sk) (markK sk) i (m,g) = s) :
    let top := Top.root Top.scanFull sk
    let run := runC sk top m i r0
    let e0 := e0C sk top m i (treeF sk) (markF sk) s
    let Next := sharedNext sk m i (treeF sk) (markF sk) j s
    let stop := StopC sk m i (treeF sk) (markF sk) j Next
    let e := Chain.stageEnd run e0 stop
    ∃ p, selectPhys (markK sk (m,g)) (fsAt sub sk (treeK sk) (markK sk) i (m,g))
      (scanReply sub sk i (m,g)) = some p ∧
      ∀ q : D, permitted (addr (s.val-n) p) q.val → row2752 q.val = some (addr (s.val-n) p) →
        q ∉ sharedStageCoords sk top m i (e n g) g := by
  intro top run e0 Next stop e
  obtain ⟨p,b,selected,order,above,windows⟩ := canonical_shared_physical_windows sk (m,g) live shared
  have historical := shared_history_from_windows sk m i j s r0 g p live b order above windows n hn
  refine ⟨p,selected,fun q allowed row => ?_⟩
  exact shared_row_not_observed sk m i (e n g) g p q selected
    (selected_shared_stratum sk (m,g) i s p selected shared strat) (Nat.sub_le _ _) historical allowed row

#print axioms canonical_shared_physical_windows
#print axioms canonical_shared_inherits_passes
#print axioms canonical_shared_row_not_observed

end
end Alias29.U2752.LogCap.Price
