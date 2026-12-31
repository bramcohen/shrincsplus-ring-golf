import SignLogHeapStepBound2752
import SignLogHeapTwoHash2752

/-!
The trace of one search is bounded by the free slots (`SignLogHeapBounded2752.md` §2 and the
trace clauses of `boundedSearchGoal`).

* `freeSlots_pos`: a nonroot frame with a free slot gives `1 ≤ freeSlots`.
* `trace_step`: under `PhaseReal`, a step that has not stopped issues `q` queries with
  `q + 2 * freeSlots (after) ≤ 2 * freeSlots (before)`, except a failed root-child append, which
  stops with `q = 1`, the heap kept, a free slot left and `active ≠ 1`.
* `trace_le`: a search of `detPhases B offer` from `c` that stops first at `n` has
  `qs.length + 2 * freeSlots (end) ≤ 2 * freeSlots c.H + (if end.active = 1 then 0 else 2)` and
  `qs.length ≤ 2 * freeSlots c.H`, with `qs = trail l I h c n`.

No hypotheses beyond the realizations of the rules; satisfiable as in `SignLogHeapStepBound2752`.
-/

namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w count addr base addr_nat seekPC)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {l : Layer} {I : Inputs} {H : Heap} {s : MachineState} {h : Hash}
  {Offer : Heap → MachineState → Prop} {L : Ledger}

theorem freeSlots_pos (ha : 2 ≤ H.active) (hc : H.active < count l)
    (room : (H.frame H.active).recs.length < capacity l H.active) : 1 ≤ freeSlots l H := by
  have mem : H.active ∈ Finset.Ico 2 (count l) := Finset.mem_Ico.2 ⟨ha,hc⟩
  have := Finset.single_le_sum (f := fun j => capacity l j - (H.frame j).recs.length)
    (fun _ _ => Nat.zero_le _) mem
  unfold freeSlots
  omega

theorem extraH_length (hd tr : Word) (a : BitVec 256) : (extraH l hd tr a).length ≤ 1 := by
  cases l <;> simp [extraH]

theorem trace_step {c : Config} (pr : PhaseReal l I Offer c s) (go : c.phase ≠ .stopped) :
    (queries l I h c).length + 2 * freeSlots l (succ l I h c).H ≤ 2 * freeSlots l c.H ∨
      ((succ l I h c).phase = .stopped ∧ (succ l I h c).H = c.H ∧
        (queries l I h c).length = 1 ∧ 1 ≤ freeSlots l c.H ∧ c.H.active ≠ 1) := by
  obtain ⟨H,ph,L⟩ := c
  cases ph with
  | seek =>
    left
    show 0 + 2 * freeSlots l (seekNext l H L).H ≤ 2 * freeSlots l H
    unfold seekNext
    split <;> exact le_of_eq (Nat.zero_add _)
  | tip =>
    left
    have ta := TipAt.of_case pr.1 pr.2.1 pr.2.2
    have act := pr.1.active
    have c2 : 2 ≤ H.active := by have tip : count l / 2 ≤ H.active := ta.tip; have := count_four l; omega
    have fs := freeSlots_insert (l := l) (H' := H.tipped l (tipAnswerH l I h H)
        (firstTwin H.top.recs ((tipAnswerH l I h H).extractLsb' 0 64)
          (Signer.Scan.Attached.Route.LowerCall.Tip.high l (tipAnswerH l I h H)))) c2 act.2 ta.room
      (fun j e => by simp only [Heap.tipped,Function.update_apply,if_neg e])
      (by simp only [Heap.tipped,Function.update_self]; exact tipFrame_length H _ _)
    have q : (tipCallsH l I h H).length ≤ 2 := by
      unfold tipCallsH
      have := extraH_length (l := l) (tipHeaderH l I H) I.tree (h (TopHash.packet (tipWordsH l I H)))
      simp only [List.length_cons]
      omega
    show (tipCallsH l I h H).length + 2 * freeSlots l (H.tipped l _ _) ≤ 2 * freeSlots l H
    omega
  | row =>
    left
    show 0 + 2 * freeSlots l (if 2 ≤ H.active then rowNext l H (H.curIdx l) L
      else rootNext l H L).H ≤ 2 * freeSlots l H
    split
    · rw [(rowNext_shape (l := l) (L := L) H _).2.1]; omega
    · rw [(rootNext_shape (l := l) (L := L) H).2.1]; omega
  | matched li ri =>
    have a : MatchAt l I H s li ri := pr
    have act := a.here.active
    show [pairQuery l I H li ri].length + 2 * freeSlots l (matchedNext l I h H li ri L).H ≤
        2 * freeSlots l H ∨
      ((matchedNext l I h H li ri L).phase = .stopped ∧ (matchedNext l I h H li ri L).H = H ∧
        [pairQuery l I H li ri].length = 1 ∧ 1 ≤ freeSlots l H ∧ H.active ≠ 1)
    unfold matchedNext
    split
    · left
      have fs := freeSlots_insert (l := l) (H' := H.matched l li ri (h (pairQuery l I H li ri))
          (firstTwin H.top.recs ((h (pairQuery l I H li ri)).extractLsb' 0 64)
            (TopHash.high (h (pairQuery l I H li ri))))) a.deep act.2 a.room
        (fun j e => by simp only [Heap.matched,Function.update_apply,if_neg e])
        (by simp only [Heap.matched,Function.update_self]; exact matchedFrame_length l H _ _ _ _)
      show 1 + 2 * freeSlots l (H.matched l _ _ _ _) ≤ 2 * freeSlots l H
      omega
    · split
      · left
        have fs := freeSlots_insert (l := l) (H' := H.appended l li ri (h (pairQuery l I H li ri)))
          a.deep act.2 a.room
          (fun j e => by rw [appended_frame_other H e])
          (by rw [appended_frame_self,appended_len]; rfl)
        show 1 + 2 * freeSlots l (H.appended l _ _ _) ≤ 2 * freeSlots l H
        omega
      · right
        exact ⟨rfl,rfl,rfl,freeSlots_pos a.deep act.2 a.room,by have := a.deep; omega⟩
  | resume n =>
    left
    show 0 + 2 * freeSlots l (if 4 ≤ H.active then rowNext l H.popped 0 L
      else rootNext l H.popped L).H ≤ 2 * freeSlots l H
    have fp : freeSlots l H.popped = freeSlots l H := rfl
    split
    · rw [(rowNext_shape (l := l) (L := L) H.popped 0).2.1,fp]; omega
    · rw [(rootNext_shape (l := l) (L := L) H.popped).2.1,fp]; omega
  | stopped => exact absurd rfl go

theorem trail_succ (c : Config) (i : ℕ) :
    trail l I h c (i + 1) = trail l I h c i ++ queries l I h ((succ l I h)^[i] c) := by
  rw [trail_add h i 1]
  simp only [trail,List.append_nil]

theorem trace_le {Inv : Heap → Ledger → Prop} (B : Books l Inv)
    (offer : ∀ H t, RootHit l I H t → Offer H t) {c : Config} {s : MachineState}
    (r : (detPhases (I := I) (h := h) B offer).Real c s) {n : ℕ}
    (live : ∀ i < n, ((succ l I h)^[i] c).phase ≠ .stopped)
    (stop : ((succ l I h)^[n] c).phase = .stopped) :
    (trail l I h c n).length + 2 * freeSlots l ((succ l I h)^[n] c).H ≤
        2 * freeSlots l c.H + (if ((succ l I h)^[n] c).H.active = 1 then 0 else 2) ∧
      (trail l I h c n).length ≤ 2 * freeSlots l c.H := by
  have D := (detPhases (I := I) (h := h) B offer).descent (psi l)
    (fun c s r nd => psi_step r.1.1 nd) r live
  have inv : ∀ i ≤ n,
      ((trail l I h c i).length + 2 * freeSlots l ((succ l I h)^[i] c).H ≤ 2 * freeSlots l c.H) ∨
      ((trail l I h c i).length + 2 * freeSlots l ((succ l I h)^[i] c).H ≤ 2 * freeSlots l c.H + 1 ∧
        1 ≤ freeSlots l ((succ l I h)^[i] c).H ∧ ((succ l I h)^[i] c).H.active ≠ 1 ∧
        ((succ l I h)^[i] c).phase = .stopped) := by
    intro i
    induction i with
    | zero => intro _; left; simp [trail]
    | succ i ih =>
      intro hi
      have nd := live i (by omega)
      have prev : (trail l I h c i).length + 2 * freeSlots l ((succ l I h)^[i] c).H ≤
          2 * freeSlots l c.H := by
        rcases ih (by omega) with p | ⟨_,_,_,st⟩
        · exact p
        · exact absurd st nd
      obtain ⟨_,t,rt⟩ := D i (by omega)
      rw [trail_succ,List.length_append,Function.iterate_succ_apply']
      rcases trace_step (h := h) (c := (succ l I h)^[i] c) rt.1.1 nd with st | ⟨st,eh,q1,f1,a1⟩
      · left; omega
      · right
        rw [eh,q1]
        exact ⟨by omega,f1,a1,st⟩
  rcases inv n le_rfl with p | ⟨p,f1,a1,_⟩
  · refine ⟨by split_ifs <;> omega,by omega⟩
  · refine ⟨by rw [if_neg a1]; omega,by omega⟩

#print axioms trace_step
#print axioms trace_le
end Alias29.U2752.LogHeap.Logical.Traverse
