import SignLogHeapLinks2752

/-!
Every search step keeps `Links` (`SignLogHeapBounded2752.md` §4, `linksStepGoal`).

* `Slot.mono`: a slot stays a slot when no record list gets shorter.
* `links_recs`: `Links` depends only on the record lists.
* `links_update`: changing one frame `a` keeps `Links` when its list does not shrink and each of
  its records keeps the child words of an old record or names two slots of the new heap.
* `mem_set_keep`: a record of `rs.set i (f (rs.getD i _))`, with `f` keeping both child words,
  has the child words of a record of `rs`.
* `links_rowNext`, `links_rootNext`, `links_tipped`, `links_matched`, `links_appended`: the
  heap updates of the step rules.
* `links_step`: if `PhaseReal l I Offer c s` (any `Offer`) and `c` has not stopped, then
  `Links l c.H → Links l (succ l I h c).H`.
* `Live`, `linksStepGoal`, `links_step_goal`: the proposition of the note, proved.

The hypotheses are jointly satisfiable: `links_zero` gives `Links` at `H₀`, and the search from
`H₀` of `SignLogHeapStartSeek2752` supplies `PhaseReal` at every live configuration.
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

variable {l : Layer} {I : Inputs} {H G : Heap} {s : MachineState} {h : Hash}
  {Offer : Heap → MachineState → Prop} {L : Ledger}

theorem Slot.mono {H' : Heap}
    (len : ∀ j, (H.frame j).recs.length ≤ (H'.frame j).recs.length) {j : ℕ} {a : Word}
    (s : Slot l H j a) : Slot l H' j a := by
  obtain ⟨j2,jc,k,hk,e⟩ := s
  exact ⟨j2,jc,k,lt_of_lt_of_le hk (len j),e⟩

theorem links_recs {H' : Heap} (e : ∀ j, (H'.frame j).recs = (H.frame j).recs)
    (lk : Links l H) : Links l H' := by
  have len : ∀ j, (H.frame j).recs.length ≤ (H'.frame j).recs.length := fun j => by rw [e]
  intro j j2 jc r m
  rw [e] at m
  obtain ⟨a,b⟩ := lk j j2 jc r m
  exact ⟨Slot.mono len a,Slot.mono len b⟩

theorem links_update {H' : Heap} {a : ℕ} (lk : Links l H)
    (other : ∀ j, j ≠ a → (H'.frame j).recs = (H.frame j).recs)
    (grow : (H.frame a).recs.length ≤ (H'.frame a).recs.length)
    (here : 2 ≤ a → a < count l / 2 → ∀ r ∈ (H'.frame a).recs,
      (∃ r0 ∈ (H.frame a).recs, r.left = r0.left ∧ r.right = r0.right) ∨
        (Slot l H' (2*a) (r.left.zeroExtend 64) ∧ Slot l H' (2*a+1) (r.right.zeroExtend 64))) :
    Links l H' := by
  have len : ∀ j, (H.frame j).recs.length ≤ (H'.frame j).recs.length := by
    intro j
    by_cases ja : j = a
    · rw [ja]; exact grow
    · rw [other j ja]
  intro j j2 jc r m
  by_cases ja : j = a
  · subst ja
    rcases here j2 jc r m with ⟨r0,m0,el,er⟩ | n
    · obtain ⟨x,y⟩ := lk j j2 jc r0 m0
      rw [el,er]
      exact ⟨Slot.mono len x,Slot.mono len y⟩
    · exact n
  · rw [other j ja] at m
    obtain ⟨x,y⟩ := lk j j2 jc r m
    exact ⟨Slot.mono len x,Slot.mono len y⟩

theorem mem_set_keep {rs : List Rec} {i : ℕ} {f : Rec → Rec}
    (hf : ∀ r, (f r).left = r.left ∧ (f r).right = r.right) {r : Rec}
    (m : r ∈ rs.set i (f (rs.getD i ⟨0,0,0,0,0,0⟩))) :
    ∃ r0 ∈ rs, r.left = r0.left ∧ r.right = r0.right := by
  by_cases hi : i < rs.length
  · rcases List.mem_or_eq_of_mem_set m with m | e
    · exact ⟨r,m,rfl,rfl⟩
    · refine ⟨rs.getD i ⟨0,0,0,0,0,0⟩,?_,?_⟩
      · rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      · rw [e]; exact hf _
  · rw [List.set_eq_of_length_le (by omega)] at m
    exact ⟨r,m,rfl,rfl⟩

theorem trunc_ext {x : Word} (hx : x.toNat < 2^32) : (x.truncate 32).zeroExtend 64 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (by omega)]

theorem rec_small {j k : ℕ} (hj : j < count l) (hk : k ≤ capacity l j) :
    (recAddr l j k).toNat < 2^32 := by
  rw [rec_toNat hj hk]
  have := lists_fit hj
  omega

theorem links_restate (lk : Links l G) (st : ℕ) (cu : BitVec 32) : Links l (G.restate st cu) :=
  links_recs (fun j => restate_recs G st cu j) lk

theorem links_rowNext (lk : Links l G) (c : ℕ) : Links l (rowNext l G c L).H := by
  unfold rowNext
  split
  · exact links_restate lk _ _
  · exact links_restate lk _ _

theorem links_rootNext (lk : Links l G) : Links l (rootNext l G L).H := by
  unfold rootNext
  split
  · exact links_restate lk _ _
  · exact links_restate lk _ _

theorem links_tipped (lk : Links l H) (tip : count l / 2 ≤ H.active) (v : BitVec 256)
    (tw : Option ℕ) : Links l (H.tipped l v tw) := by
  refine links_update (a := H.active) lk ?_ ?_ ?_
  · intro j ja
    show ((Function.update H.frame H.active (tipFrame l H v tw)) j).recs = _
    rw [Function.update_of_ne ja]
  · show (H.frame H.active).recs.length ≤
      ((Function.update H.frame H.active (tipFrame l H v tw)) H.active).recs.length
    rw [Function.update_self]
    unfold tipFrame
    cases tw <;> simp [Heap.top]
  · intro _ jc
    omega

/-- The heap update of a nonroot match or a root-child append keeps `Links`. -/
theorem links_insert {H' : Heap} {li ri : ℕ} (lk : Links l H) {rs : List Rec} {f : Rec → Rec}
    (hf : ∀ r, (f r).left = r.left ∧ (f r).right = r.right) (o : Option ℕ) {new : Rec}
    (fr : ∀ j, (H'.frame j).recs = if j = H.active then
      (match o with
        | none => H.top.recs
        | some i => H.top.recs.set i (f (H.top.recs.getD i ⟨0,0,0,0,0,0⟩))) ++ [new]
      else (H.frame j).recs)
    (nl : new.left = (recAddr l H.lc li).truncate 32)
    (nr : new.right = (recAddr l (H.lc+1) ri).truncate 32)
    (deep : 2 ≤ H.active) (join : H.active < count l / 2)
    (hli : li < (H.frame H.lc).recs.length) (hri : ri < (H.frame (H.lc+1)).recs.length)
    (room : ∀ j, 2 ≤ j → j < count l → (H.frame j).recs.length ≤ capacity l j) :
    Links l H' := by
  have c2 : count l / 2 * 2 ≤ count l := Nat.div_mul_le_self _ _
  have lc2 : H.lc + 1 < count l := by unfold Heap.lc; omega
  have ne0 : H.lc ≠ H.active := by unfold Heap.lc; omega
  have ne1 : H.lc + 1 ≠ H.active := by unfold Heap.lc; omega
  have e0 := fr H.lc
  have e1 := fr (H.lc+1)
  rw [if_neg ne0] at e0
  rw [if_neg ne1] at e1
  refine links_update (a := H.active) lk ?_ ?_ ?_
  · intro j ja
    rw [fr j,if_neg ja]
  · rw [fr H.active,if_pos rfl]
    cases o <;> simp [Heap.top]
  · intro _ _ r m
    rw [fr H.active,if_pos rfl,List.mem_append] at m
    rcases m with m | m
    · left
      cases o with
      | none => exact ⟨r,m,rfl,rfl⟩
      | some i => exact mem_set_keep hf m
    · right
      rw [List.mem_singleton] at m
      subst m
      rw [nl,nr]
      have kl := room H.lc (by unfold Heap.lc; omega) (by omega)
      have kr := room (H.lc+1) (by unfold Heap.lc; omega) lc2
      refine ⟨⟨by omega,by unfold Heap.lc at lc2; omega,li,?_,?_⟩,
        ⟨by omega,by unfold Heap.lc at lc2; omega,ri,?_,?_⟩⟩
      · have : 2 * H.active = H.lc := rfl
        rw [this,e0]; exact hli
      · rw [trunc_ext (rec_small (l := l) (j := H.lc) (k := li) (by omega) (by omega))]; rfl
      · have : 2 * H.active + 1 = H.lc + 1 := rfl
        rw [this,e1]; exact hri
      · rw [trunc_ext (rec_small (l := l) (k := ri) lc2 (by omega))]; rfl

theorem links_step {c : Config} (pr : PhaseReal l I Offer c s) (go : c.phase ≠ .stopped)
    (lk : Links l c.H) : Links l (succ l I h c).H := by
  obtain ⟨H,ph,L⟩ := c
  cases ph with
  | seek =>
    show Links l (seekNext l H L).H
    unfold seekNext
    split
    · exact lk
    · exact lk
    · exact lk
    · exact lk
  | tip =>
    have ta := TipAt.of_case pr.1 pr.2.1 pr.2.2
    exact links_tipped lk ta.tip _ _
  | row =>
    show Links l (if 2 ≤ H.active then rowNext l H (H.curIdx l) L else rootNext l H L).H
    split
    · exact links_rowNext lk _
    · exact links_rootNext lk
  | matched li ri =>
    have a : MatchAt l I H s li ri := pr
    have room := a.here.real.room
    show Links l (matchedNext l I h H li ri L).H
    unfold matchedNext
    split
    · let v := h (pairQuery l I H li ri)
      let tw := firstTwin H.top.recs (v.extractLsb' 0 64) (TopHash.high v)
      refine links_insert (li := li) (ri := ri) (rs := H.top.recs)
        (new := pairRec l H li ri v (LogHeap.modulus l (H.active / 2)) (if tw.isSome then 1 else 0))
        lk (f := Rec.flagged) (fun _ => ⟨rfl,rfl⟩)
        (firstTwin H.top.recs ((h (pairQuery l I H li ri)).extractLsb' 0 64)
          (TopHash.high (h (pairQuery l I H li ri)))) ?_ rfl rfl a.deep a.join a.hli a.hri room
      intro j
      show ((Function.update H.frame H.active _) j).recs = _
      by_cases ja : j = H.active
      · subst ja; rw [Function.update_self,if_pos rfl]; unfold matchedFrame
        dsimp only [tw,v] <;>
          cases firstTwin H.top.recs ((h (pairQuery l I H li ri)).extractLsb' 0 64)
            (TopHash.high (h (pairQuery l I H li ri))) <;> rfl
      · rw [Function.update_of_ne ja,if_neg ja]
    · split
      · refine links_insert (li := li) (ri := ri) (rs := H.top.recs)
          (new := pairRec l H li ri (h (pairQuery l I H li ri)) (LogHeap.modulus l (H.active / 2)) 0) lk
          (f := fun r => r.linked (recAddr l H.active H.top.recs.length)) (fun _ => ⟨rfl,rfl⟩)
          ((tagIdx H.top (H.label l (h (pairQuery l I H li ri)))).getLast?) ?_ rfl rfl
          a.deep a.join a.hli a.hri room
        intro j
        show ((Function.update H.frame H.active _) j).recs = _
        by_cases ja : j = H.active
        · subst ja; rw [Function.update_self,if_pos rfl]; unfold appendedFrame
          dsimp only <;>
            cases (tagIdx H.top (H.label l (h (pairQuery l I H li ri)))).getLast? <;> rfl
        · rw [Function.update_of_ne ja,if_neg ja]
      · exact lk
  | resume n =>
    show Links l (if 4 ≤ H.active then rowNext l H.popped 0 L else rootNext l H.popped L).H
    have lp : Links l H.popped := lk
    split
    · exact links_rowNext lp _
    · exact links_rootNext lp
  | stopped => exact absurd rfl go

/-- A live configuration of the search, as in `SignLogHeapBounded2752.md` §1. -/
def Live (l : Layer) (I : Inputs) (c : Config) (s : MachineState) : Prop :=
  RealS l I (RootHit l I) (fun _ _ => True) c s

def linksStepGoal : Prop :=
  ∀ l I h c s, Live l I c s → c.phase ≠ .stopped →
    Links l c.H → Links l (succ l I h c).H

theorem links_step_goal : linksStepGoal :=
  fun _ _ _ _ _ live go lk => links_step live.1.1 go lk

/-- A property kept by every rule holds, with a realization, at every iterate before the first
stop (rule induction; `DetPhases.run` exports only the last realization). -/
theorem _root_.Alias29.U2752.LogHeap.Logical.DetPhases.reach {h : Hash} (P : DetPhases l h)
    (Q : P.C → Prop) (step : ∀ c s, P.Real c s → ¬ P.Done c → Q c → Q (P.next c))
    {c : P.C} {s : MachineState} (r : P.Real c s) (q : Q c) {n : ℕ}
    (live : ∀ i < n, ¬ P.Done (P.next^[i] c)) :
    ∀ i ≤ n, Q (P.next^[i] c) ∧ ∃ t, P.Real (P.next^[i] c) t := by
  intro i
  induction i with
  | zero => intro _; exact ⟨q,s,r⟩
  | succ i ih =>
    intro hi
    obtain ⟨qi,t,ri⟩ := ih (by omega)
    have nd := live i (by omega)
    obtain ⟨_,u,_,ru,_⟩ := P.rule _ t ri nd
    rw [Function.iterate_succ_apply']
    exact ⟨step _ t ri nd qi,u,ru⟩

/-- `Links` at every iterate of a search before its first stop. -/
theorem links_reach {Inv : Heap → Ledger → Prop} (B : Books l Inv)
    (offer : ∀ H t, RootHit l I H t → Offer H t) {c : Config} {s : MachineState}
    (r : (detPhases (I := I) (h := h) B offer).Real c s) (lk : Links l c.H) {n : ℕ}
    (live : ∀ i < n, ((succ l I h)^[i] c).phase ≠ .stopped) :
    ∀ i ≤ n, Links l ((succ l I h)^[i] c).H := by
  intro i hi
  exact ((detPhases (I := I) (h := h) B offer).reach (fun c => Links l c.H)
    (fun c s r nd q => links_step r.1.1 nd q) r lk live i hi).1

#print axioms links_recs
#print axioms links_update
#print axioms links_insert
#print axioms links_step
end Alias29.U2752.LogHeap.Logical.Traverse
