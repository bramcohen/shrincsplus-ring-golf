import SignLogHeapRank2752
import SignLogHeapRuleChildMiss2752
import SignLogHeapRootAllowance2752
import SignLogHeapBudget2752
import SignLogHeapRuleChildRun2752
import SignLogHeapShape2752

/-!
The run of one search, assembled from the phase rules (cost plan H8, instantiation of
`SignLogHeapMeasure2752`).

Configurations `Config` are a logical heap, a phase and the ledger so far. The phases and their
machine realization `PhaseReal`:

* `seek`: `AtSeek` (seek word 0).
* `tip`, `row`: `Here` (`Realizes`, the active bounds, x4 the active frame) at seek word 65 or
  24 and the branch taken (`seekCase l H = .tip` or `.row`): the `tip` and `row` outcomes of
  `SeekEnd` with the bounds of `AtSeek`. A row also carries the join registers `RowRegs`
  (drawn and partner child, STEP, side bit, CUR) of `seek_rule_regs`.
* `matched li ri`: `MatchAt` (matched word).
* `resume n`: `AtResume` (seek word 18).
* `stopped`: `Realizes` at `LogHeads.missPC l`, or `Offer H s` (the root offer, a parameter).

The rank is `(remaining l H, weight, count l − H.active)` in the lexicographic order `lex3`, with
weights stopped 0, matched and tip 1, row 2, seek 3, resume 4.

`Real` is `PhaseReal`, the ledger invariant `Inv`, and the heap shape `ShapeOf` of
`SignLogHeapShape2752`: `Shape l H (some n)` at `resume n`, nothing at `stopped`, and
`Shape l H none` at every other phase. The seek dispatch, the descent and the three insertions
preserve it here; the row rules preserve it in `SignLogHeapRuleRow2752`.

`Rules` holds the hypotheses.
* `tip`, `row`, `resume`: one rule each for the phases whose machine rules are not in Lean yet
  (H3-H5). Each takes a realized configuration of its phase to a realized configuration of lower
  rank, with a stopped prefix, its hash calls, and a ledger growth covering the steps. The shapes
  they are expected to have: a tip inserts at the active frame and goes to `resume`
  (`remaining_insert` gives the drop). A row hits, going to `matched` at the same heap (weight drop),
  or exhausts and advances STEP, going to `seek` (`halfSteps` drops). A resume pops to the parent and
  continues its row to `matched` (weight drop) or to an advance. Any of them may stop.
* `Inv`: an invariant on heap and ledger (the counting argument of H9), with one preservation
  hypothesis for each rule proven here: a seek head adds `head` (18 steps), a nonroot match adds
  a body with `7n` loop steps, a root-child append adds a body with `10b+5` loop steps, a
  root-child miss adds `2627` loop steps.

The rules proven here are the seek dispatch (`seek_rule`), the nonroot match (`MatchAt.run`) and
both root-child cases (`MatchAt.run_root`, `MatchAt.run_miss`).

* `search_run`: from `AtSeek l I H s` with `Inv H L` and `Shape l H none`, the run reaches a stopped configuration,
  a state `t` at Miss or at the offer, realizing a heap `H'` with `Inv H' L'`, in `k` steps with
  `k + L.steps ≤ L'.steps`, making the hash calls `qs`.

The hypotheses are jointly satisfiable: with `Inv` always true, `Offer` always true and the three
rules sending every configuration to `stopped`, all fields hold (stopped has rank weight 0 at the same
heap). They are the rule statements H3-H5 still owed and the H9 counting argument. The start shape
`Shape l H none` holds at the empty heap at the root (every length, STEP and CUR zero).
-/

namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr seekPC)
open TopSeek (loc)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3000000

inductive Phase where
  | seek
  | tip
  | row
  | matched (li ri : ℕ)
  | resume (n : ℕ)
  | stopped

structure Config where
  H : Heap
  phase : Phase
  L : Ledger

def _root_.Alias29.U2752.LogHeap.Logical.Ledger.add (L M : Ledger) : Ledger :=
  ⟨L.heads + M.heads,L.scans + M.scans,L.bodies + M.bodies,L.suffix + M.suffix,L.loops + M.loops⟩

theorem _root_.Alias29.U2752.LogHeap.Logical.Ledger.steps_add (L M : Ledger) : (L.add M).steps = L.steps + M.steps := by
  simp only [Ledger.add,Ledger.steps,fixedCost]; ring

/-- One seek head. -/
def head : Ledger := ⟨1,0,0,0,0⟩
/-- One output body with `k` loop steps. -/
def body (k : ℕ) : Ledger := ⟨0,0,1,0,k⟩
/-- Loop steps only. -/
def loopsOnly (k : ℕ) : Ledger := ⟨0,0,0,0,k⟩

def weight : Phase → ℕ
  | .stopped => 0
  | .matched _ _ => 1
  | .tip => 1
  | .row => 2
  | .seek => 3
  | .resume _ => 4

def rank (l : Layer) (c : Config) : ℕ × ℕ × ℕ :=
  (remaining l c.H,weight c.phase,count l - c.H.active)

variable {l : Layer} {I : Inputs}

def PhaseReal (l : Layer) (I : Inputs) (Offer : Heap → MachineState → Prop) (c : Config)
    (s : MachineState) : Prop :=
  match c.phase with
  | .seek => AtSeek l I c.H s
  | .tip => Here l I c.H s ∧ s.pc = loc (seekPC l) 65 ∧ seekCase l c.H = .tip
  | .row => Here l I c.H s ∧ s.pc = loc (seekPC l) 24 ∧ seekCase l c.H = .row ∧ RowRegs c.H s
  | .matched li ri => MatchAt l I c.H s li ri
  | .resume n => AtResume l I c.H s n
  | .stopped => (Realizes l I c.H s ∧ s.pc = LogHeads.missPC l) ∨ Offer c.H s

/-- The heap shape each phase carries. -/
def ShapeOf (l : Layer) (c : Config) : Prop :=
  match c.phase with
  | .resume n => Shape l c.H (some n)
  | .stopped => True
  | _ => Shape l c.H none

def Real (l : Layer) (I : Inputs) (Offer : Heap → MachineState → Prop)
    (Inv : Heap → Ledger → Prop) (c : Config) (s : MachineState) : Prop :=
  PhaseReal l I Offer c s ∧ Inv c.H c.L ∧ ShapeOf l c

/-- A step of a rule: a stopped prefix to a realized configuration of lower rank. -/
def Step (l : Layer) (I : Inputs) (h : Hash) (Offer : Heap → MachineState → Prop)
    (Inv : Heap → Ledger → Prop) (c : Config) (s : MachineState) : Prop :=
  ∃ c' t k qs, lex3 (rank l) c' c ∧ Real l I Offer Inv c' t ∧
    Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
    TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k qs ∧
    k + c.L.steps ≤ c'.L.steps

/-- The hypotheses: the three rules not yet in Lean, and the ledger invariant. -/
structure Rules (l : Layer) (I : Inputs) (h : Hash) (Offer : Heap → MachineState → Prop)
    (Inv : Heap → Ledger → Prop) : Prop where
  tip : ∀ H L s, Real l I Offer Inv ⟨H,.tip,L⟩ s → Step l I h Offer Inv ⟨H,.tip,L⟩ s
  row : ∀ H L s, Real l I Offer Inv ⟨H,.row,L⟩ s → Step l I h Offer Inv ⟨H,.row,L⟩ s
  resume : ∀ H L n s, Real l I Offer Inv ⟨H,.resume n,L⟩ s → Step l I h Offer Inv ⟨H,.resume n,L⟩ s
  seekInv : ∀ H L, Inv H L → Inv H (L.add head)
  descendInv : ∀ H L, Inv H L → Inv H.descend (L.add head)
  matchInv : ∀ H L li ri v tw, Inv H L →
    Inv (H.matched l li ri v tw) (L.add (body (7 * H.top.recs.length)))
  appendInv : ∀ H L li ri v, Inv H L →
    Inv (H.appended l li ri v) (L.add (body (10 * (tagIdx H.top (H.label l v)).length + 5)))
  missInv : ∀ H L, Inv H L → Inv H (L.add (loopsOnly 2627))

variable {h : Hash} {Offer : Heap → MachineState → Prop} {Inv : Heap → Ledger → Prop}
  {H : Heap} {L : Ledger} {s : MachineState} {li ri : ℕ}

theorem seek_step (at0 : AtSeek l I H s) (inv : Inv H L) (sh : Shape l H none)
    (R : Rules l I h Offer Inv) :
    Step l I h Offer Inv ⟨H,.seek,L⟩ s := by
  obtain ⟨t,pl,fin,rr⟩ := seek_rule_regs at0
  obtain ⟨pre,trace⟩ := pl.quiet.sound h
  have le := seekSteps_le l H
  have hs : seekSteps l H + L.steps ≤ (L.add head).steps := by
    rw [Ledger.steps_add]; simp only [head,Ledger.steps,fixedCost]; omega
  have act := at0.active
  generalize hc : seekCase l H = cs at fin rr
  cases cs with
  | full =>
    exact ⟨⟨H,.stopped,L.add head⟩,t,_,[],lex3_snd rfl (by simp [rank,weight]),
      ⟨.inl fin,R.seekInv H L inv,trivial⟩,pre,trace,hs⟩
  | tip =>
    exact ⟨⟨H,.tip,L.add head⟩,t,_,[],lex3_snd rfl (by simp [rank,weight]),
      ⟨⟨⟨fin.1,act,fin.2.2⟩,fin.2.1,hc⟩,R.seekInv H L inv,sh⟩,pre,trace,hs⟩
  | row =>
    exact ⟨⟨H,.row,L.add head⟩,t,_,[],lex3_snd rfl (by simp [rank,weight]),
      ⟨⟨⟨fin.1,act,fin.2.2⟩,fin.2.1,hc,rr rfl⟩,R.seekInv H L inv,sh⟩,pre,trace,hs⟩
  | descend =>
    refine ⟨⟨H.descend,.seek,L.add head⟩,t,_,[],?_,
      ⟨fin,R.descendInv H L inv,sh.descend (descend_facts hc).1 (descend_facts hc).2⟩,pre,trace,hs⟩
    exact lex3_thd (remaining_descend (l := l) (H := H)) rfl (descend_active act.1 act.2)

theorem match_step (a : MatchAt l I H s li ri) (inv : Inv H L) (sh : Shape l H none)
    (R : Rules l I h Offer Inv) :
    Step l I h Offer Inv ⟨H,.matched li ri,L⟩ s := by
  have hA := a.here.active.2
  have room := a.room
  by_cases d4 : 4 ≤ H.active
  · obtain ⟨t,k,tw,pre,trace,cost,_,res⟩ := a.run d4 h
    refine ⟨⟨H.matched l li ri (h (pairQuery l I H li ri)) tw,.resume H.top.recs.length,
      L.add (body (7 * H.top.recs.length))⟩,t,k,_,?_,
      ⟨res,R.matchInv H L li ri _ tw inv,
        sh.insert_update a.two (matchedFrame_length l H li ri _ tw) rfl rfl
          (fun e => absurd e (by omega))⟩,pre,trace,?_⟩
    · have := remaining_matched (l := l) (li := li) (ri := ri)
          (v := h (pairQuery l I H li ri)) (tw := tw) a.two hA room
      exact lex3_fst (show remaining l (H.matched l li ri (h (pairQuery l I H li ri)) tw) <
        remaining l H by omega)
    · rw [Ledger.steps_add]; simp only [body,Ledger.steps,fixedCost]; omega
  · have one : H.active = 2 ∨ H.active = 3 := by have := a.two; omega
    let v := h (pairQuery l I H li ri)
    by_cases ok : (tagIdx H.top (H.label l v)).length < 256 ∧
        ∀ k, k < H.top.recs.length →
          (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).tag = BitVec.ofNat 32 (H.label l v) →
          (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).lo ≠ v.extractLsb' 0 64 ∨
          (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).hi ≠ TopHash.high v
    · obtain ⟨t,k,pre,trace,cost,res⟩ := a.run_root one h ok.1 ok.2
      have tagA : H.active / 2 = 1 →
          ((appendedFrame l H li ri v).recs.getD H.top.recs.length ⟨0,0,0,0,0,0⟩).tag.toNat < 128 := by
        intro h1
        have mr := modulus_root l
        rw [appended_recs,List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [oldRecs_len]),oldRecs_len,Nat.sub_self]
        simp only [List.getElem?_cons_zero,Option.getD_some,pairRec,BitVec.toNat_ofNat,h1]
        have := Nat.mod_lt (v.toNat % 2^120) mr.1
        omega
      refine ⟨⟨H.appended l li ri v,.resume H.top.recs.length,
        L.add (body (10 * (tagIdx H.top (H.label l v)).length + 5))⟩,t,k,_,?_,
        ⟨res,R.appendInv H L li ri v inv,
          sh.insert_update a.two (appended_len l H li ri v) rfl rfl tagA⟩,pre,trace,?_⟩
      · have := remaining_appended (l := l) (li := li) (ri := ri) (v := v) a.two hA room
        exact lex3_fst (show remaining l (H.appended l li ri v) < remaining l H by omega)
      · have cost' : k ≤ 10 * (tagIdx H.top (H.label l v)).length + 59 := cost
        rw [Ledger.steps_add]; simp only [body,Ledger.steps,fixedCost]; omega
    · have dup : 256 ≤ (tagIdx H.top (H.label l v)).length ∨
          ∃ k, k < H.top.recs.length ∧
            (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).tag = BitVec.ofNat 32 (H.label l v) ∧
            (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).lo = v.extractLsb' 0 64 ∧
            (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).hi = TopHash.high v := by
        by_contra nd
        push Not at nd
        apply ok
        refine ⟨nd.1,fun k hk tag => ?_⟩
        by_cases e : (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).lo = v.extractLsb' 0 64
        · exact .inr (nd.2 k hk tag e)
        · exact .inl e
      obtain ⟨t,k,pre,trace,cost,res,pc⟩ := a.run_miss one h dup
      refine ⟨⟨H,.stopped,L.add (loopsOnly 2627)⟩,t,k,_,lex3_snd rfl (by simp [rank,weight]),
        ⟨.inl ⟨res,pc⟩,R.missInv H L inv,trivial⟩,pre,trace,?_⟩
      rw [Ledger.steps_add]; simp only [loopsOnly,Ledger.steps,fixedCost]; omega

/-- The phase system of one search. -/
def phases (R : Rules l I h Offer Inv) : Phases l h where
  C := Config
  Real := Real l I Offer Inv
  Done := fun c => c.phase = .stopped
  lt := lex3 (rank l)
  wf := lex3_wf (rank l)
  spent := fun c => c.L.steps
  rule := by
    rintro ⟨H,ph,L⟩ s ⟨pr,inv,sh⟩ nd
    cases ph with
    | seek => exact seek_step pr inv sh R
    | tip => exact R.tip H L s ⟨pr,inv,sh⟩
    | row => exact R.row H L s ⟨pr,inv,sh⟩
    | matched li ri => exact match_step pr inv sh R
    | resume n => exact R.resume H L n s ⟨pr,inv,sh⟩
    | stopped => exact absurd rfl nd

/-- The run of one search from a seek reaches Miss or the offer. -/
theorem search_run (R : Rules l I h Offer Inv) {H : Heap} {L : Ledger} {s : MachineState}
    (at0 : AtSeek l I H s) (inv : Inv H L) (sh : Shape l H none) :
    ∃ H' L' t k qs, Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k qs ∧
      ((Realizes l I H' t ∧ t.pc = LogHeads.missPC l) ∨ Offer H' t) ∧ Inv H' L' ∧
      k + L.steps ≤ L'.steps := by
  obtain ⟨⟨H',ph,L'⟩,t,k,qs,d,⟨pr,inv',_⟩,pre,trace,le⟩ :=
    (phases R).run ⟨H,.seek,L⟩ s ⟨at0,inv,sh⟩
  change ph = .stopped at d
  subst d
  exact ⟨H',L',t,k,qs,pre,trace,pr,inv',le⟩

end Alias29.U2752.LogHeap.Logical.Traverse
