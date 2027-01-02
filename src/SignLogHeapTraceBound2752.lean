import SignLogHeapSearchDet2752
import SignLogHeapTwoHash2752

namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
variable {l : Layer} {I : Inputs} {H G : Heap} {s : MachineState} {h : Hash}
  {Offer : Heap → MachineState → Prop} {L : Ledger}

def phi (c : Config) : ℤ :=
  match c.phase with
  | .seek => if c.H.top.cur ≠ 0 then 3 else 1
  | .tip => 0
  | .row => 2
  | .matched _ _ => 1
  | .resume _ => 5
  | .stopped => 0

def psi (l : Layer) (c : Config) : ℤ :=
  6 * (freeSlots l c.H : ℤ) - 3 * (Nat.log 2 c.H.active : ℤ) + phi c

theorem phi_seek_le (c : Config) (e : c.phase = .seek) : phi c ≤ 3 := by
  unfold phi; rw [e]; change (if c.H.top.cur ≠ 0 then (3 : ℤ) else 1) ≤ 3; split_ifs <;> omega

theorem freeSlots_congr (len : ∀ j, (G.frame j).recs.length = (H.frame j).recs.length) :
    freeSlots l G = freeSlots l H :=
  Finset.sum_congr rfl (fun j _ => by rw [len j])

theorem freeSlots_insert {H' : Heap} (ha : 2 ≤ H.active) (hc : H.active < count l)
    (room : (H.frame H.active).recs.length < capacity l H.active)
    (same : ∀ j, j ≠ H.active → (H'.frame j).recs.length = (H.frame j).recs.length)
    (len : (H'.frame H.active).recs.length = (H.frame H.active).recs.length + 1) :
    freeSlots l H' + 1 = freeSlots l H := by
  have mem : H.active ∈ Finset.Ico 2 (count l) := Finset.mem_Ico.2 ⟨ha,hc⟩
  unfold freeSlots
  rw [← Finset.add_sum_erase _ _ mem,← Finset.add_sum_erase _ _ mem]
  have rest : ∑ j ∈ (Finset.Ico 2 (count l)).erase H.active,
      (capacity l j - (H'.frame j).recs.length) =
      ∑ j ∈ (Finset.Ico 2 (count l)).erase H.active,
      (capacity l j - (H.frame j).recs.length) :=
    Finset.sum_congr rfl (fun j m => by rw [same j (Finset.ne_of_mem_erase m)])
  rw [rest,len]
  omega

theorem freeSlots_restate (G : Heap) (st : ℕ) (cu : BitVec 32) :
    freeSlots l (G.restate st cu) = freeSlots l G :=
  freeSlots_congr (fun j => by rw [restate_recs])

theorem restate_cur (G : Heap) (st : ℕ) (cu : BitVec 32) : (G.restate st cu).top.cur = cu := by
  show ((G.restate st cu).frame G.active).cur = cu
  rw [restate_frame,if_pos rfl]

theorem log_double {a b : ℕ} (ha : 1 ≤ a) (hb : b < 2) : Nat.log 2 (2 * a + b) = Nat.log 2 a + 1 := by
  rw [Nat.log_of_one_lt_of_le (by decide) (by omega)]
  rw [show (2 * a + b) / 2 = a by omega]

theorem log_half {a : ℕ} (ha : 2 ≤ a) : Nat.log 2 (a / 2) + 1 = Nat.log 2 a := by
  rw [Nat.log_of_one_lt_of_le (b := 2) (n := a) (by decide) ha]



theorem rowNext_shape (G : Heap) (c : ℕ) :
    (rowNext l G c L).H.active = G.active ∧ freeSlots l (rowNext l G c L).H = freeSlots l G ∧
      phi (rowNext l G c L) ≤ 1 := by
  unfold rowNext
  split
  · refine ⟨rfl,freeSlots_restate _ _ _,?_⟩
    show (if (G.advanced).top.cur ≠ 0 then (3 : ℤ) else 1) ≤ 1
    rw [Heap.advanced,restate_cur,if_neg (by simp)]
  · exact ⟨rfl,freeSlots_restate _ _ _,by show (1 : ℤ) ≤ 1; rfl⟩

theorem rootNext_shape (G : Heap) :
    (rootNext l G L).H.active = G.active ∧ freeSlots l (rootNext l G L).H = freeSlots l G ∧
      phi (rootNext l G L) ≤ 1 := by
  unfold rootNext
  split
  · refine ⟨rfl,freeSlots_restate _ _ _,?_⟩
    show (if (G.advanced).top.cur ≠ 0 then (3 : ℤ) else 1) ≤ 1
    rw [Heap.advanced,restate_cur,if_neg (by simp)]
  · exact ⟨rfl,freeSlots_restate _ _ _,by show (0 : ℤ) ≤ 1; decide⟩

theorem tipFrame_length (H : Heap) (v : BitVec 256) (tw : Option ℕ) :
    (tipFrame l H v tw).recs.length = H.top.recs.length + 1 := by
  cases tw <;> simp [tipFrame]

theorem psi_step {c : Config} (pr : PhaseReal l I Offer c s) (go : c.phase ≠ .stopped) :
    psi l (succ l I h c) + 1 ≤ psi l c := by
  obtain ⟨H,ph,L⟩ := c
  have c8 : 8 ≤ count l := by cases l <;> decide
  cases ph with
  | seek =>
    have a : AtSeek l I H s := pr
    show psi l (seekNext l H L) + 1 ≤ psi l ⟨H,.seek,L⟩
    unfold seekNext
    unfold psi
    have p0 : (1 : ℤ) ≤ phi ⟨H,.seek,L⟩ := by
      unfold phi; show (1 : ℤ) ≤ if H.top.cur ≠ 0 then 3 else 1; split_ifs <;> omega
    split
    · show _ + (0 : ℤ) + 1 ≤ _; dsimp only; omega
    · show _ + (0 : ℤ) + 1 ≤ _; dsimp only; omega
    · rename_i e
      have cu : H.top.cur ≠ 0 := by
        unfold seekCase at e; split_ifs at e <;> first | assumption | cases e
      have : phi ⟨H,.seek,L⟩ = 3 := by unfold phi; show (if H.top.cur ≠ 0 then (3 : ℤ) else 1) = 3; rw [if_pos cu]
      show _ + (2 : ℤ) + 1 ≤ _
      dsimp only; omega
    · rename_i e
      have cu : H.top.cur = 0 := by
        unfold seekCase at e; split_ifs at e <;> first | (exact of_not_not (by assumption)) | cases e
      have p1 : phi ⟨H,.seek,L⟩ = 1 := by
        unfold phi; show (if H.top.cur ≠ 0 then (3 : ℤ) else 1) = 1; rw [if_neg (by simpa using cu)]
      have p3 := phi_seek_le (⟨H.descend,.seek,L.add head⟩ : Config) rfl
      have fs : freeSlots l H.descend = freeSlots l H := rfl
      have lg : Nat.log 2 H.descend.active = Nat.log 2 H.active + 1 := by
        show Nat.log 2 (2 * H.active + H.top.step % 2) = _
        exact log_double a.active.1 (Nat.mod_lt _ (by decide))
      dsimp only
      rw [fs,lg]
      push_cast
      omega
  | tip =>
    have ta := TipAt.of_case pr.1 pr.2.1 pr.2.2
    have act := pr.1.active
    have c2 : 2 ≤ H.active := by have tip : count l / 2 ≤ H.active := ta.tip; have := count_four l; omega
    have fs := freeSlots_insert (l := l) (H' := H.tipped l (tipAnswerH l I h H)
        (firstTwin H.top.recs ((tipAnswerH l I h H).extractLsb' 0 64)
          (Signer.Scan.Attached.Route.LowerCall.Tip.high l (tipAnswerH l I h H)))) c2 act.2 ta.room
      (fun j e => by simp only [Heap.tipped,Function.update_apply,if_neg e])
      (by simp only [Heap.tipped,Function.update_self]; exact tipFrame_length H _ _)
    show 6 * (freeSlots l (H.tipped l _ _) : ℤ) - 3 * (Nat.log 2 (H.tipped l _ _).active : ℤ) + 5 + 1 ≤
      6 * (freeSlots l H : ℤ) - 3 * (Nat.log 2 H.active : ℤ) + 0
    have : (H.tipped l (tipAnswerH l I h H) (firstTwin H.top.recs
        ((tipAnswerH l I h H).extractLsb' 0 64)
        (Signer.Scan.Attached.Route.LowerCall.Tip.high l (tipAnswerH l I h H)))).active = H.active := rfl
    rw [this]
    omega
  | row =>
    show psi l (if 2 ≤ H.active then rowNext l H (H.curIdx l) L else rootNext l H L) + 1 ≤
      psi l ⟨H,.row,L⟩
    unfold psi
    have p2 : phi ⟨H,.row,L⟩ = 2 := rfl
    split
    · obtain ⟨e1,e2,e3⟩ := rowNext_shape (l := l) (L := L) H (H.curIdx l)
      rw [e1,e2,p2]; dsimp only; omega
    · obtain ⟨e1,e2,e3⟩ := rootNext_shape (l := l) (L := L) H
      rw [e1,e2,p2]; dsimp only; omega
  | matched li ri =>
    have a : MatchAt l I H s li ri := pr
    have act := a.here.active
    have p1 : phi ⟨H,.matched li ri,L⟩ = 1 := rfl
    show psi l (matchedNext l I h H li ri L) + 1 ≤ psi l ⟨H,.matched li ri,L⟩
    unfold psi
    rw [p1]
    unfold matchedNext
    split
    · have fs := freeSlots_insert (l := l) (H' := H.matched l li ri (h (pairQuery l I H li ri))
          (firstTwin H.top.recs ((h (pairQuery l I H li ri)).extractLsb' 0 64)
            (TopHash.high (h (pairQuery l I H li ri))))) a.deep act.2 a.room
        (fun j e => by simp only [Heap.matched,Function.update_apply,if_neg e])
        (by simp only [Heap.matched,Function.update_self]; exact matchedFrame_length l H _ _ _ _)
      show 6 * (freeSlots l (H.matched l _ _ _ _) : ℤ) - 3 * (Nat.log 2 H.active : ℤ) + 5 + 1 ≤ _
      dsimp only; omega
    · split
      · have fs := freeSlots_insert (l := l) (H' := H.appended l li ri (h (pairQuery l I H li ri)))
          a.deep act.2 a.room
          (fun j e => by rw [appended_frame_other H e])
          (by rw [appended_frame_self,appended_len]; rfl)
        show 6 * (freeSlots l (H.appended l _ _ _) : ℤ) - 3 * (Nat.log 2 H.active : ℤ) + 5 + 1 ≤ _
        dsimp only; omega
      · show 6 * (freeSlots l H : ℤ) - 3 * (Nat.log 2 H.active : ℤ) + 0 + 1 ≤ _
        dsimp only; omega
  | resume n =>
    have a : AtResume l I H s n := pr
    have lg := log_half a.active.1
    have p5 : phi ⟨H,.resume n,L⟩ = 5 := rfl
    have fp : freeSlots l H.popped = freeSlots l H := rfl
    have ap : H.popped.active = H.active / 2 := rfl
    show psi l (if 4 ≤ H.active then rowNext l H.popped 0 L else rootNext l H.popped L) + 1 ≤
      psi l ⟨H,.resume n,L⟩
    unfold psi
    rw [p5]
    split
    · obtain ⟨e1,e2,e3⟩ := rowNext_shape (l := l) (L := L) H.popped 0
      rw [e1,e2,fp,ap]
      have : (Nat.log 2 H.active : ℤ) = Nat.log 2 (H.active / 2) + 1 := by rw [← lg]; push_cast; ring
      dsimp only; omega
    · obtain ⟨e1,e2,e3⟩ := rootNext_shape (l := l) (L := L) H.popped
      rw [e1,e2,fp,ap]
      have : (Nat.log 2 H.active : ℤ) = Nat.log 2 (H.active / 2) + 1 := by rw [← lg]; push_cast; ring
      dsimp only; omega
  | stopped => exact absurd rfl go

theorem active_succ {c : Config} (pr : PhaseReal l I Offer c s) (go : c.phase ≠ .stopped) :
    (succ l I h c).H.active < count l := by
  obtain ⟨H,ph,L⟩ := c
  have c8 : 8 ≤ count l := by cases l <;> decide
  have c4 := count_four l
  cases ph with
  | seek =>
    have a : AtSeek l I H s := pr
    show (seekNext l H L).H.active < count l
    unfold seekNext
    split
    · exact a.active.2
    · exact a.active.2
    · exact a.active.2
    · rename_i e
      show 2 * H.active + H.top.step % 2 < count l
      have := Nat.mod_lt H.top.step (show 0 < 2 by decide)
      unfold seekCase at e
      split_ifs at e <;> omega
  | tip => exact pr.1.active.2
  | row =>
    show (if 2 ≤ H.active then rowNext l H (H.curIdx l) L else rootNext l H L).H.active < count l
    split
    · rw [(rowNext_shape (l := l) (L := L) H _).1]; exact pr.1.active.2
    · rw [(rootNext_shape (l := l) (L := L) H).1]; exact pr.1.active.2
  | matched li ri =>
    have a : MatchAt l I H s li ri := pr
    show (matchedNext l I h H li ri L).H.active < count l
    unfold matchedNext
    split
    · exact a.here.active.2
    · split
      · exact a.here.active.2
      · exact a.here.active.2
  | resume n =>
    have a : AtResume l I H s n := pr
    have hi := a.active.2
    show (if 4 ≤ H.active then rowNext l H.popped 0 L else rootNext l H.popped L).H.active < count l
    split
    · rw [(rowNext_shape (l := l) (L := L) H.popped 0).1]
      show H.active / 2 < count l; omega
    · rw [(rootNext_shape (l := l) (L := L) H.popped).1]
      show H.active / 2 < count l; omega
  | stopped => exact absurd rfl go


theorem _root_.Alias29.U2752.LogHeap.Logical.DetPhases.descent {h : Hash} (P : DetPhases l h)
    (V : P.C → ℤ) (dec : ∀ c s, P.Real c s → ¬ P.Done c → V (P.next c) + 1 ≤ V c)
    {c : P.C} {s : MachineState} (r : P.Real c s) {n : ℕ}
    (live : ∀ i < n, ¬ P.Done (P.next^[i] c)) :
    ∀ i ≤ n, V (P.next^[i] c) + i ≤ V c ∧ ∃ t, P.Real (P.next^[i] c) t := by
  intro i
  induction i with
  | zero => intro _; exact ⟨by simp,s,r⟩
  | succ i ih =>
    intro hi
    obtain ⟨vi,t,ri⟩ := ih (by omega)
    have nd := live i (by omega)
    obtain ⟨_,u,_,ru,_⟩ := P.rule _ t ri nd
    have d := dec _ t ri nd
    rw [Function.iterate_succ_apply']
    refine ⟨?_,u,ru⟩
    push_cast
    omega

theorem log_small {a : ℕ} (ha : a < count l) : Nat.log 2 a ≤ 10 := by
  have c : count l ≤ 1984 := by cases l <;> decide
  by_cases a0 : a = 0
  · rw [a0]; simp
  · have := Nat.log_lt_of_lt_pow (b := 2) (x := 11) a0 (by omega)
    omega


theorem steps_le {Inv : Heap → Ledger → Prop} (B : Books l Inv)
    (offer : ∀ H t, RootHit l I H t → Offer H t) {c : Config} {s : MachineState}
    (r : (detPhases (I := I) (h := h) B offer).Real c s) (go : c.phase ≠ .stopped) {n : ℕ}
    (live : ∀ i < n, ((succ l I h)^[i] c).phase ≠ .stopped) :
    (n : ℤ) + psi l ((succ l I h)^[n] c) ≤ psi l c ∧
      ((succ l I h)^[n] c).H.active < count l := by
  have D := (detPhases (I := I) (h := h) B offer).descent (psi l)
    (fun c s r nd => psi_step (h := h) r.1.1 nd) r live
  refine ⟨by rw [add_comm]; exact (D n le_rfl).1,?_⟩
  cases n with
  | zero =>
    have := r.1.1
    revert this
    obtain ⟨H,ph,L⟩ := c
    cases ph <;> intro pr
    · exact pr.active.2
    · exact pr.1.active.2
    · exact pr.1.active.2
    · exact pr.here.active.2
    · exact pr.active.2
    · exact absurd rfl go
  | succ m =>
    obtain ⟨_,t,rt⟩ := D m (by omega)
    rw [Function.iterate_succ_apply']
    exact active_succ (h := h) rt.1.1 (live m (by omega))


theorem steps_le_root {Inv : Heap → Ledger → Prop} (B : Books l Inv)
    (offer : ∀ H t, RootHit l I H t → Offer H t) {H : Heap} {L : Ledger} {s : MachineState}
    (r : (detPhases (I := I) (h := h) B offer).Real ⟨H,.seek,L⟩ s) (one : H.active = 1) {n : ℕ}
    (live : ∀ i < n, ((succ l I h)^[i] ⟨H,.seek,L⟩).phase ≠ .stopped) :
    n ≤ 6 * freeSlots l H + 33 := by
  obtain ⟨b,act⟩ := steps_le B offer r (by intro e; cases e) live
  have lg := log_small act
  have fs : (0 : ℤ) ≤ freeSlots l ((succ l I h)^[n] ⟨H,.seek,L⟩).H := by positivity
  have p0 : (0 : ℤ) ≤ phi ((succ l I h)^[n] ⟨H,.seek,L⟩) := by
    unfold phi; split <;> (try split_ifs) <;> omega
  have p3 := phi_seek_le (⟨H,.seek,L⟩ : Config) rfl
  unfold psi at b
  dsimp only at b
  rw [one] at b
  simp only [Nat.log_one_right,Nat.cast_zero,mul_zero,sub_zero] at b
  omega
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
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
end

end Alias29.U2752.LogHeap.Logical.Traverse
