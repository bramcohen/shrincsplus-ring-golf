import SignLogHeapRules2752
import SignLogHeapTipDet2752
import SignLogHeapDetRun2752
import SignLogHeapRowDet2752
import SignLogHeapRootDet2752
import Uniform2752JoinPartner

/-!
The lower search with its end heap and query list as functions of the starting configuration
(deterministic restatement, see `docs/reduction/LowerSearchDet2752.md`; `succ` and `queries` here
are the note's `next` and `calls`).

* `succ l I h : Config → Config`: the configuration each phase rule reaches, read from the logical
  fields only. A seek follows `seekCase`. A tip appends the reply `tipAnswerH` with the twin
  `firstTwin`. A row below the root takes the first equal partner (`firstHit` on `partTag`,
  `drawnTag`) or advances. The root row takes the head of `rootRest`, or advances. A match appends
  `h (pairQuery …)` (with `firstTwin` below the root children; at a root child the append when
  `Fresh`, else Miss). A resume pops and runs the row of the parent.
* `queries l I h : Config → List Query`: `tipCallsH` at a tip, `[pairQuery …]` at a match, else
  empty.
* `Det l I h Offer Inv c s`: the step of a rule with these successors: the rank falls, and the
  image runs from `s` to a realization of `succ c`, with trace `queries c` and steps within the
  ledger growth. `head_det_of` turns a `Step` witness with the right successor into `HeadDet`,
  strengthening `Det` with preservation of the saved words (SignLogHeadFrame2752).
* `det_seek_step`, `det_match_step`, `det_tip_step`, `det_row_step`, `det_resume_step`,
  `det_root_row_step`, `det_root_resume_step`: the phase rules of `SignLogHeapTraverse2752`,
  `SignLogHeapRuleTip2752`, `SignLogHeapRuleRow2752`, `SignLogHeapRuleResume2752` and
  `SignLogHeapRootRow2752`. Their `_head` variants give `HeadDet` before projection.
* `RealS`: `Real` with the stop refinement `AtRootOffer` (a stopped heap at the root holds the
  offer), carried by every rule's successor: a Miss ends away from the root (`full_ne` at a Full
  seek, `a.two` at a refused append). `Outcome`: Miss with `active ≠ 1`, or `RootHit`.
  `Outcome.sync`: two outcomes at one heap are both Miss or both root hits with the same pair.
* `detPhases`: the `DetPhases` instance. `search_det`: one search from a seek stops at the first
  index `n` with `(succ^[n] c).phase = stopped`, at Miss or an offer, with the trace
  `trail l I h c n` (the queries of `succ^[m] c` for `m < n`). `search_pair`: two realizations of the same seek configuration stop at the same
  configuration (heap, ledger), end in the same case (both Miss, or both root hits with the same
  `x17`, `x18`) and emit the same query list; end states, lengths and step bounds stay per run. `RootHit.same`: at a root hit the returned pair `x17`, `x18` is a
  function of the end heap, so the two runs return the same pair.

Named hypotheses: `Books l Inv`, the ledger preservation of each booked transition (the hypotheses
of `rules_of`), and `offer : ∀ H t, RootHit l I H t → Offer H t`. They hold with `Inv` and `Offer`
always true (`books_true`).
-/

namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w count addr base addr_nat seekPC)
open TopSeek (Span Kept loc word_eq_getWord32 stateAddr incWord current)
open LogHeads.Append (Chain pointer)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {l : Layer} {I : Inputs} {H : Heap} {s t : MachineState} {n j : ℕ} {xs : List Word} {d : Word}
variable {h : Hash} {Offer : Heap → MachineState → Prop} {Inv : Heap → Ledger → Prop} {L : Ledger}
  {li ri : ℕ}

/-- The ledger hypotheses of `rules_of`. -/
structure Books (l : Layer) (Inv : Heap → Ledger → Prop) : Prop where
  seekInv : ∀ H L, Inv H L → Inv H (L.add head)
  descendInv : ∀ H L, Inv H L → Inv H.descend (L.add head)
  matchInv : ∀ H L li ri v tw, Inv H L →
    Inv (H.matched l li ri v tw) (L.add (body (7 * H.top.recs.length)))
  appendInv : ∀ H L li ri v, Inv H L →
    Inv (H.appended l li ri v) (L.add (body (10 * (tagIdx H.top (H.label l v)).length + 5)))
  missInv : ∀ H L, Inv H L → Inv H (L.add (loopsOnly 2627))
  tipInv : ∀ H L v tw, Inv H L → Inv (H.tipped l v tw) (L.add (body (7 * H.top.recs.length)))
  rowAdv : ∀ H L, Inv H L → Inv H.advanced (L.add (rowBook (H.rowEnd - H.curIdx l)))
  rowHit : ∀ H L i, Inv H L → i < H.rowEnd - H.curIdx l →
    Inv (H.cursored ((recAddr l H.other (H.curIdx l + i + 1)).truncate 32)) (L.add (rowBook (i + 1)))
  resAdv : ∀ H L, Inv H L → Inv H.popped.advanced (L.add (rowBook H.popped.rowEnd))
  resHit : ∀ H L i, Inv H L → i < H.popped.rowEnd →
    Inv (H.popped.cursored ((recAddr l H.popped.other (i + 1)).truncate 32)) (L.add (rowBook (i + 1)))
  rootAdv : ∀ H L, Inv H L → Inv H.advanced (L.add (rowBook 0))
  rootHit : ∀ H L cu, Inv H L → Inv (H.cursored cu) (L.add (rowBook 0))
  rootResAdv : ∀ H L, Inv H L → Inv H.popped.advanced (L.add (rowBook 0))
  rootResHit : ∀ H L cu, Inv H L → Inv (H.popped.cursored cu) (L.add (rowBook 0))

/-- `Books` is satisfiable: every ledger hypothesis holds for the invariant that is always true. -/
theorem books_true (l : Layer) : Books l (fun _ _ => True) :=
  ⟨fun _ _ _ => trivial,fun _ _ _ => trivial,fun _ _ _ _ _ _ _ => trivial,fun _ _ _ _ _ _ => trivial,
    fun _ _ _ => trivial,fun _ _ _ _ _ => trivial,fun _ _ _ => trivial,fun _ _ _ _ _ => trivial,
    fun _ _ _ => trivial,fun _ _ _ _ _ => trivial,fun _ _ _ => trivial,fun _ _ _ _ => trivial,
    fun _ _ _ => trivial,fun _ _ _ _ => trivial⟩

/-- The successor of a seek. -/
def seekNext (l : Layer) (H : Heap) (L : Ledger) : Config :=
  match seekCase l H with
  | .full => ⟨H,.stopped,L.add head⟩
  | .tip => ⟨H,.tip,L.add head⟩
  | .row => ⟨H,.row,L.add head⟩
  | .descend => ⟨H.descend,.seek,L.add head⟩

/-- The successor of a row of `G` from partner slot `c`. -/
def rowNext (l : Layer) (G : Heap) (c : ℕ) (L : Ledger) : Config :=
  match firstHit (fun j => G.partTag (c + j) == G.drawnTag) (G.rowEnd - c) with
  | none => ⟨G.advanced,.seek,L.add (rowBook (G.rowEnd - c))⟩
  | some i => ⟨G.cursored ((recAddr l G.other (c + i + 1)).truncate 32),
      .matched (G.hitLeft (c + i)) (G.hitRight (c + i)),L.add (rowBook (i + 1))⟩

section OrderedRow
open Uniform2752.JoinPartner (entry pending)

/-- The equality test of the installed row on an ordered pair of logical ranks. -/
def rowMatchTest (H : Heap) (p : ℕ × ℕ) : Bool :=
  (H.leftRec p.1).tag == (H.rightRec p.2).tag

/-- The matching portion of the partner strip at the given physical cursor index. -/
def rowPending (H : Heap) (cursor : ℕ) : List (ℕ × ℕ) :=
  pending (rowMatchTest H) H.top.step cursor (H.rowEnd - cursor)

theorem row_hit_entry (H : Heap) (p : ℕ) :
    entry H.top.step p = (H.hitLeft p, H.hitRight p) := by
  by_cases even : H.top.step % 2 = 0
  · simp [entry, Heap.hitLeft, Heap.hitRight, even]
  · have odd : H.top.step % 2 = 1 := by omega
    simp [entry, Heap.hitLeft, Heap.hitRight, odd]

private theorem row_test_entry (H : Heap) (p : ℕ) :
    rowMatchTest H (entry H.top.step p) = (H.partTag p == H.drawnTag) := by
  by_cases even : H.top.step % 2 = 0
  · apply Bool.eq_iff_iff.mpr
    simp only [rowMatchTest, entry, Heap.leftRec, Heap.rightRec, Heap.lc, Heap.partTag,
      Heap.drawnTag, Heap.supplier, Heap.other, even, if_true, Nat.add_zero, Nat.sub_zero,
      beq_iff_eq]
    exact eq_comm
  · have odd : H.top.step % 2 = 1 := by omega
    simp [rowMatchTest, entry, Heap.leftRec, Heap.rightRec, Heap.lc, Heap.partTag,
      Heap.drawnTag, Heap.supplier, Heap.other, odd]

/-- No matching partner means an empty remaining discovery strip and an advance. -/
theorem rowNext_empty_pending (l : Layer) (H : Heap) (c : ℕ) (L : Ledger)
    (empty : firstHit (fun j => H.partTag (c + j) == H.drawnTag) (H.rowEnd - c) = none) :
    rowPending H c = [] ∧ rowNext l H c L = ⟨H.advanced, .seek, L.add (rowBook (H.rowEnd - c))⟩ := by
  have skip := (firstHit_none _ _).mp empty
  refine ⟨Uniform2752.JoinPartner.empty ?_, by simp only [rowNext, empty]⟩
  intro j hj matched
  simp only [row_test_entry, skip j hj, Bool.false_eq_true] at matched

/-- A resumed row takes the first pending pair and saves the cursor of its suffix. -/
theorem rowNext_pending_hit (l : Layer) (H : Heap) (c : ℕ) (L : Ledger) {i : ℕ}
    (hit : firstHit (fun j => H.partTag (c + j) == H.drawnTag) (H.rowEnd - c) = some i)
    (partner : H.other < count l) (room : H.rowEnd ≤ capacity l H.other) :
    rowPending H c = (H.hitLeft (c + i), H.hitRight (c + i)) :: rowPending H (c + i + 1) ∧
      (rowNext l H c L).phase = .matched (H.hitLeft (c + i)) (H.hitRight (c + i)) ∧
      (rowNext l H c L).H.curIdx l = c + i + 1 := by
  obtain ⟨inside, skip, accepted⟩ := (firstHit_some _ _ _).mp hit
  have split := Uniform2752.JoinPartner.next_hit
    (test := rowMatchTest H) (s := H.top.step) (k := c) (n := H.rowEnd - c) (i := i) inside
    (fun j hj matched => by simp only [row_test_entry, skip j hj, Bool.false_eq_true] at matched)
    (by simpa only [row_test_entry] using accepted)
  refine ⟨?_, by simp only [rowNext, hit], ?_⟩
  · unfold rowPending
    rw [split, row_hit_entry, show H.rowEnd - c - (i + 1) = H.rowEnd - (c + i + 1) by omega]
  · let next := H.cursored ((recAddr l H.other (c + i + 1)).truncate 32)
    have saved : next.top.cur = (recAddr l H.other (c + i + 1)).truncate 32 := by
      simp only [next, Heap.cursored, restate_top]
    have samePartner : next.other = H.other := by
      simp only [next, Heap.other, Heap.cursored, restate_top, restate_active]
    simp only [rowNext, hit]
    change next.curIdx l = c + i + 1
    apply curIdx_eq (by rw [samePartner]; exact partner)
      (by rw [samePartner]; omega)
    rw [samePartner]
    exact saved

/-- The compared rank pair identifies its half-step even when the two ranks tie. -/
theorem row_hit_half_step (H : Heap) {p : ℕ} (inside : p < H.rowEnd) :
    (if H.hitRight p < H.hitLeft p then 2 * H.hitLeft p else 2 * H.hitRight p + 1) =
      H.top.step := by
  unfold Heap.rowEnd at inside
  by_cases odd : H.top.step % 2 = 1
  · simp only [Heap.hitLeft, Heap.hitRight, if_pos odd]
    split <;> omega
  · simp only [Heap.hitLeft, Heap.hitRight, if_neg odd]
    split <;> omega

/-- A frame's search position, ordered by its half-step and then its saved cursor. -/
def frameCursorLe (a b : Frame) : Prop :=
  a.step < b.step ∨ a.step = b.step ∧ a.cur.toNat ≤ b.cur.toNat

theorem frame_cursor_le_refl (frame : Frame) : frameCursorLe frame frame :=
  .inr ⟨rfl, le_rfl⟩

theorem frame_cursor_le_trans {a b c : Frame} (left : frameCursorLe a b) (right : frameCursorLe b c) :
    frameCursorLe a c := by
  unfold frameCursorLe at *
  omega

private theorem record_cursor_nat {l : Layer} {j n : ℕ}
    (frame : j < count l) (bound : n ≤ capacity l j) :
    ((recAddr l j n).truncate 32).toNat = (lists l j).toNat + 32 * n := by
  have fits := lists_fit (l := l) frame
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, rec_toNat (l := l) frame bound]
  exact Nat.mod_eq_of_lt (by omega)

/-- A lower row hit strictly advances the saved cursor within the same partner frame. -/
theorem rowNext_hit_cursor_increases (l : Layer) (H : Heap) (c : ℕ) (L : Ledger) {i : ℕ}
    (hit : firstHit (fun j => H.partTag (c + j) == H.drawnTag) (H.rowEnd - c) = some i)
    (partner : H.other < count l) (room : H.rowEnd ≤ capacity l H.other)
    (saved : H.top.cur = 0 ∨ H.top.cur = (recAddr l H.other c).truncate 32) :
    H.top.cur.toNat < (rowNext l H c L).H.top.cur.toNat := by
  have inside := ((firstHit_some _ _ _).mp hit).1
  have rank : c + i + 1 ≤ capacity l H.other := by omega
  simp only [rowNext, hit, Heap.cursored, restate_top]
  rw [record_cursor_nat (l := l) partner rank]
  rcases saved with zero | old
  · rw [zero]
    change 0 < (lists l H.other).toNat + 32 * (c + i + 1)
    omega
  · rw [old, record_cursor_nat (l := l) partner (show c ≤ capacity l H.other by omega)]
    omega

private theorem rowNext_frame_cursor_le (l : Layer) (H : Heap) (c : ℕ) (L : Ledger) (j : ℕ)
    (partner : H.other < count l) (room : H.rowEnd ≤ capacity l H.other)
    (saved : H.top.cur = 0 ∨ H.top.cur = (recAddr l H.other c).truncate 32) :
    frameCursorLe (H.frame j) ((rowNext l H c L).H.frame j) := by
  by_cases active : j = H.active
  · subst j
    change frameCursorLe H.top (rowNext l H c L).H.top
    cases hit : firstHit (fun p => H.partTag (c + p) == H.drawnTag) (H.rowEnd - c)
    · left
      simp only [rowNext, hit, Heap.advanced, restate_top, Nat.lt_succ_self]
    · right
      refine ⟨?_, (rowNext_hit_cursor_increases l H c L hit partner room saved).le⟩
      simp only [rowNext, hit, Heap.cursored, restate_top]
  · unfold rowNext
    split <;>
      simpa only [Heap.advanced, Heap.cursored, restate_frame, if_neg active]
        using frame_cursor_le_refl (H.frame j)

#print axioms rowNext_hit_cursor_increases

#print axioms rowNext_empty_pending
#print axioms rowNext_pending_hit
#print axioms row_hit_half_step
end OrderedRow

/-- The successor of the root row of `G`. -/
def rootNext (l : Layer) (G : Heap) (L : Ledger) : Config :=
  match (G.rootRest l).head? with
  | none => ⟨G.advanced,.seek,L.add (rowBook 0)⟩
  | some y => ⟨G.cursored ((y + 28).truncate 32),.stopped,L.add (rowBook 0)⟩

private theorem rootNext_other_cursor_le (l : Layer) (H : Heap) (L : Ledger) {j : ℕ}
    (other : j ≠ H.active) : frameCursorLe (H.frame j) ((rootNext l H L).H.frame j) := by
  unfold rootNext
  split <;>
    simpa only [Heap.advanced, Heap.cursored, restate_frame, if_neg other]
      using frame_cursor_le_refl (H.frame j)

private theorem updated_frame_cursor_le (H : Heap) (frame : Frame) (j : ℕ)
    (step : frame.step = H.top.step) (cursor : frame.cur = H.top.cur) :
    frameCursorLe (H.frame j) ((Function.update H.frame H.active frame) j) := by
  rw [Function.update_apply]
  split_ifs with active
  · subst j
    change frameCursorLe H.top frame
    exact .inr ⟨step.symm, by rw [cursor]⟩
  · exact frame_cursor_le_refl _

/-- A pair reply that a root child accepts: room in its bucket and no equal record. -/
def Fresh (l : Layer) (H : Heap) (v : BitVec 256) : Prop :=
  (tagIdx H.top (H.label l v)).length < 256 ∧
    ∀ k, k < H.top.recs.length →
      (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).tag = BitVec.ofNat 32 (H.label l v) →
      (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).lo ≠ v.extractLsb' 0 64 ∨
      (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).hi ≠ TopHash.high v

open Classical in
/-- The successor of a match. -/
noncomputable def matchedNext (l : Layer) (I : Inputs) (h : Hash) (H : Heap) (li ri : ℕ)
    (L : Ledger) : Config :=
  if 4 ≤ H.active then
    ⟨H.matched l li ri (h (pairQuery l I H li ri))
        (firstTwin H.top.recs ((h (pairQuery l I H li ri)).extractLsb' 0 64)
          (TopHash.high (h (pairQuery l I H li ri)))),
      .resume H.top.recs.length,L.add (body (7 * H.top.recs.length))⟩
  else if Fresh l H (h (pairQuery l I H li ri)) then
    ⟨H.appended l li ri (h (pairQuery l I H li ri)),.resume H.top.recs.length,
      L.add (body (10 * (tagIdx H.top (H.label l (h (pairQuery l I H li ri)))).length + 5))⟩
  else ⟨H,.stopped,L.add (loopsOnly 2627)⟩

/-- The configuration each phase rule reaches. -/
noncomputable def succ (l : Layer) (I : Inputs) (h : Hash) : Config → Config
  | ⟨H,.seek,L⟩ => seekNext l H L
  | ⟨H,.tip,L⟩ =>
    ⟨H.tipped l (tipAnswerH l I h H)
        (firstTwin H.top.recs ((tipAnswerH l I h H).extractLsb' 0 64)
          (Signer.Scan.Attached.Route.LowerCall.Tip.high l (tipAnswerH l I h H))),
      .resume H.top.recs.length,L.add (body (7 * H.top.recs.length))⟩
  | ⟨H,.row,L⟩ => if 2 ≤ H.active then rowNext l H (H.curIdx l) L else rootNext l H L
  | ⟨H,.matched li ri,L⟩ => matchedNext l I h H li ri L
  | ⟨H,.resume _,L⟩ => if 4 ≤ H.active then rowNext l H.popped 0 L else rootNext l H.popped L
  | ⟨H,.stopped,L⟩ => ⟨H,.stopped,L⟩

/-- The queries each phase rule issues. -/
def queries (l : Layer) (I : Inputs) (h : Hash) : Config → List Query
  | ⟨H,.tip,_⟩ => tipCallsH l I h H
  | ⟨H,.matched li ri,_⟩ => [pairQuery l I H li ri]
  | _ => []

/-- A lower-heap request uses the next rank of its active frame. Double tips also use scratch. -/
structure DrawOrdinal where
  frame : ℕ
  rank : ℕ
  scratch : Bool
  deriving DecidableEq

/-- Ordinals corresponding to the ordered calls of this phase, before any commit or refusal. -/
def drawOrdinals (l : Layer) : Config → List DrawOrdinal
  | ⟨H, .tip, _⟩ =>
    match l with
    | .ht0 => [⟨H.active, H.top.recs.length, false⟩]
    | _ => [⟨H.active, H.top.recs.length, true⟩, ⟨H.active, H.top.recs.length, false⟩]
  | ⟨H, .matched _ _, _⟩ => [⟨H.active, H.top.recs.length, false⟩]
  | _ => []

theorem queries_length_drawOrdinals (l : Layer) (I : Inputs) (h : Hash) (c : Config) :
    (queries l I h c).length = (drawOrdinals l c).length := by
  rcases c with ⟨H, ph, L⟩
  cases ph <;> cases l <;> rfl

private theorem draw_ordinal_frame_rank (l : Layer) (c : Config) {o : DrawOrdinal}
    (member : o ∈ drawOrdinals l c) :
    o.frame = c.H.active ∧ o.rank = c.H.top.recs.length := by
  rcases c with ⟨H, ph, L⟩
  cases ph <;> cases l <;> simp [drawOrdinals] at member <;> aesop

private theorem updated_recs_length (H : Heap) (frame : Frame) (j : ℕ)
    (length : frame.recs.length = H.top.recs.length + 1) :
    ((Function.update H.frame H.active frame) j).recs.length =
      (H.frame j).recs.length + if j = H.active then 1 else 0 := by
  rw [Function.update_apply]
  split_ifs with same
  · subst j
    exact length
  · simp

private theorem rowNext_recs (l : Layer) (H : Heap) (cursor : ℕ) (L : Ledger) (j : ℕ) :
    ((rowNext l H cursor L).H.frame j).recs = (H.frame j).recs := by
  unfold rowNext
  split <;> simp only [Heap.advanced, Heap.cursored, restate_recs]

private theorem rootNext_recs (l : Layer) (H : Heap) (L : Ledger) (j : ℕ) :
    ((rootNext l H L).H.frame j).recs = (H.frame j).recs := by
  unfold rootNext
  split <;> simp only [Heap.advanced, Heap.cursored, restate_recs]

/-- A phase that issues queries grows its frame or stops the search. -/
private theorem phase_recs_length (c : Config) :
    (∀ j, ((succ l I h c).H.frame j).recs.length =
      (c.H.frame j).recs.length + if j = c.H.active then 1 else 0) ∨
    ((∀ j, ((succ l I h c).H.frame j).recs.length = (c.H.frame j).recs.length) ∧
      (drawOrdinals l c = [] ∨ (succ l I h c).phase = .stopped)) := by
  rcases c with ⟨H, ph, L⟩
  cases ph with
  | seek =>
    refine .inr ⟨fun j => ?_, .inl rfl⟩
    simp only [succ, seekNext]
    split <;> rfl
  | row =>
    refine .inr ⟨fun j => ?_, .inl rfl⟩
    simp only [succ]
    split
    · exact congrArg List.length (rowNext_recs l H (H.curIdx l) L j)
    · exact congrArg List.length (rootNext_recs l H L j)
  | resume n =>
    refine .inr ⟨fun j => ?_, .inl rfl⟩
    simp only [succ]
    split
    · exact congrArg List.length (rowNext_recs l H.popped 0 L j)
    · exact congrArg List.length (rootNext_recs l H.popped L j)
  | stopped => exact .inr ⟨fun _ => rfl, .inl rfl⟩
  | tip =>
    left
    intro j
    simp only [succ, Heap.tipped]
    exact updated_recs_length H _ j (tipFrame_length l H _ _)
  | matched li ri =>
    simp only [succ, matchedNext]
    split
    · left
      intro j
      simp only [Heap.matched]
      exact updated_recs_length H _ j (matchedFrame_length l H li ri _ _)
    · split
      · left
        intro j
        simp only [Heap.appended]
        exact updated_recs_length H _ j (appended_len l H li ri _)
      · exact .inr ⟨fun _ => rfl, .inr rfl⟩

theorem successor_frame_length_mono (c : Config) (j : ℕ) :
    (c.H.frame j).recs.length ≤ ((succ l I h c).H.frame j).recs.length := by
  rcases phase_recs_length (l := l) (I := I) (h := h) c with inc | ⟨same, _⟩
  · rw [inc]
    exact Nat.le_add_right _ _
  · rw [same] <;> exact le_rfl

theorem draw_ordinal_lt_next_or_stopped (c : Config) {o : DrawOrdinal}
    (member : o ∈ drawOrdinals l c) :
    o.rank < ((succ l I h c).H.frame o.frame).recs.length ∨
      (succ l I h c).phase = .stopped := by
  rcases phase_recs_length (l := l) (I := I) (h := h) c with inc | ⟨_, empty | stopped⟩
  · left
    obtain ⟨frame, rank⟩ := draw_ordinal_frame_rank l c member
    rw [inc, frame, rank, if_pos rfl]
    exact Nat.lt_succ_self _
  · rw [empty] at member
    cases member
  · exact .inr stopped

/-- Agreement on the reference queries of a phase fixes its exact next heap and calls. -/
theorem phase_replay_of_agreement {h' : Hash} (c : Config)
    (agree : ∀ q ∈ queries l I h c, h' q = h q) :
    succ l I h' c = succ l I h c ∧ queries l I h' c = queries l I h c := by
  rcases c with ⟨H, ph, L⟩
  cases ph with
  | seek => exact ⟨rfl, rfl⟩
  | row => exact ⟨rfl, rfl⟩
  | resume _ => exact ⟨rfl, rfl⟩
  | stopped => exact ⟨rfl, rfl⟩
  | matched li ri =>
    have answer := agree (pairQuery l I H li ri) (by simp [queries])
    exact ⟨by simp only [succ, matchedNext, answer], rfl⟩
  | tip =>
    change ∀ q ∈ tipCallsH l I h H, h' q = h q at agree
    have first := agree (TopHash.packet (tipWordsH l I H)) (by simp [tipCallsH])
    have answer : tipAnswerH l I h' H = tipAnswerH l I h H := by
      unfold tipAnswerH
      rw [first]
      cases l with
      | ht0 => rfl
      | ht1 => exact agree _ (by simp [tipCallsH, extraH])
      | ht2 => exact agree _ (by simp [tipCallsH, extraH])
    exact ⟨by simp only [succ, answer], by simp only [queries, tipCallsH, first]⟩

/-- The ordered lower join packet uses neither of the two tip kinds. -/
theorem lower_tip_packet_ne_pair (l : Layer) (I J : Inputs) (H G : Heap)
    (again : Bool) (answer : BitVec 256) (li ri : ℕ)
    (leaf : count l / 2 ≤ H.active) (tipBound : H.active < count l) (rank : H.top.recs.length < 128)
    (positive : 1 ≤ G.active) (internal : G.active < count l / 2) :
    lowerTipPacket l I H again answer ≠ pairQuery l J G li ri := by
  intro eq
  have kind := congrArg (fun q : Query => (ShrincsGolfCandidate.S2795.Wire.unpackWord q.2 0).toNat %
    2 ^ 16) eq
  rw [lower_tip_packet_kind l I H again answer leaf tipBound rank,
    lower_pair_packet_kind l J G li ri positive internal] at kind
  cases l <;> cases again <;> simp [tipBaseKind, pairBaseKind, choose] at kind

#print axioms lower_tip_packet_ne_pair

theorem succ_seek : succ l I h ⟨H,.seek,L⟩ = seekNext l H L := rfl
theorem succ_row :
    succ l I h ⟨H,.row,L⟩ = if 2 ≤ H.active then rowNext l H (H.curIdx l) L else rootNext l H L := rfl
theorem succ_matched : succ l I h ⟨H,.matched li ri,L⟩ = matchedNext l I h H li ri L := rfl
theorem succ_resume : succ l I h ⟨H,.resume n,L⟩ =
    if 4 ≤ H.active then rowNext l H.popped 0 L else rootNext l H.popped L := rfl

/-- A stopped configuration at the root holds the offer: a Miss never ends at the root. -/
def AtRootOffer (Offer : Heap → MachineState → Prop) (c : Config) (t : MachineState) : Prop :=
  c.phase = .stopped → c.H.active = 1 → Offer c.H t

/-- `Real` with the stop refinement `AtRootOffer`. -/
def RealS (l : Layer) (I : Inputs) (Offer : Heap → MachineState → Prop)
    (Inv : Heap → Ledger → Prop) (c : Config) (t : MachineState) : Prop :=
  Real l I Offer Inv c t ∧ AtRootOffer Offer c t

/-- The installed frame and capacity bounds for an assigned lower-search ordinal. -/
def DrawOrdinal.InRange (l : Layer) (o : DrawOrdinal) : Prop :=
  2 ≤ o.frame ∧ o.frame < count l ∧ o.rank < capacity l o.frame ∧
    (o.scratch = true → l ≠ .ht0 ∧ count l / 2 ≤ o.frame)

theorem draw_ordinal_in_range {c : Config} {o : DrawOrdinal} (r : RealS l I Offer Inv c s)
    (member : o ∈ drawOrdinals l c) : o.InRange l := by
  rcases c with ⟨H, phase, L⟩
  cases phase with
  | seek => simp [drawOrdinals] at member
  | row => simp [drawOrdinals] at member
  | resume _ => simp [drawOrdinals] at member
  | stopped => simp [drawOrdinals] at member
  | matched li ri =>
    have matched : MatchAt l I H s li ri := r.1.1
    have output : o = ⟨H.active, H.top.recs.length, false⟩ := by
      simpa [drawOrdinals] using member
    subst o
    exact ⟨matched.deep, matched.here.active.2, matched.room, by simp⟩
  | tip =>
    have source : Here l I H s ∧ s.pc = loc (seekPC l) 65 ∧ seekCase l H = .tip := r.1.1
    have draw := TipAt.of_case source.1 source.2.1 source.2.2
    obtain ⟨frame, rank⟩ := draw_ordinal_frame_rank l _ member
    refine ⟨by simpa only [frame] using draw.two, by simpa only [frame] using draw.here.active.2,
      by simpa only [frame, rank] using draw.room, fun scratch => ?_⟩
    refine ⟨?_, by simpa only [frame] using draw.tip⟩
    intro first
    subst l
    have output : o = ⟨H.active, H.top.recs.length, false⟩ := by
      simpa [drawOrdinals] using member
    simp [output] at scratch

theorem full_ne (hc : seekCase l H = .full) : H.active ≠ 1 := by
  intro h1
  unfold seekCase at hc
  rw [if_pos h1] at hc
  split_ifs at hc <;> cases hc

/-- A rule step with the determined successor and queries. -/
def Det (l : Layer) (I : Inputs) (h : Hash) (Offer : Heap → MachineState → Prop)
    (Inv : Heap → Ledger → Prop) (c : Config) (s : MachineState) : Prop :=
  lex3 (rank l) (succ l I h c) c ∧
    ∃ t k, RealS l I Offer Inv (succ l I h c) t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (queries l I h c) ∧
      k + c.L.steps ≤ (succ l I h c).L.steps

/-- Retain the same machine witness and its preserved words together. -/
def HeadDet (l : Layer) (I : Inputs) (h : Hash) (Offer : Heap → MachineState → Prop)
    (Inv : Heap → Ledger → Prop) (c : Config) (s : MachineState) : Prop :=
  lex3 (rank l) (succ l I h c) c ∧
    ∃ t k, RealS l I Offer Inv (succ l I h c) t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (queries l I h c) ∧
      HeadFrame s t ∧ k + c.L.steps ≤ (succ l I h c).L.steps

theorem HeadDet.forget {c : Config} (p : HeadDet l I h Offer Inv c s) :
    Det l I h Offer Inv c s := by
  obtain ⟨lt,t,k,r,pre,tr,_,cost⟩ := p
  exact ⟨lt,t,k,r,pre,tr,cost⟩

theorem det_of {c : Config}
    (w : ∃ c' t k qs, c' = succ l I h c ∧ qs = queries l I h c ∧ lex3 (rank l) c' c ∧
      Real l I Offer Inv c' t ∧ AtRootOffer Offer c' t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k qs ∧
      k + c.L.steps ≤ c'.L.steps) : Det l I h Offer Inv c s := by
  obtain ⟨c',t,k,qs,e,q,lt,r,x,p,tr,b⟩ := w
  subst e; subst q
  exact ⟨lt,t,k,⟨r,x⟩,p,tr,b⟩

def FrameDet (l : Layer) (I : Inputs) (h : Hash) (Offer : Heap → MachineState → Prop)
    (Inv : Heap → Ledger → Prop) (c : Config) (s : MachineState) : Prop :=
  let u := succ l I h c
  lex3 (rank l) u c ∧
    ∃ t k, RealS l I Offer Inv u t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (queries l I h c) ∧
      StepFrame h s t (queries l I h c) (u.L.steps - c.L.steps) ∧
      k + c.L.steps ≤ u.L.steps

theorem FrameDet.head {c : Config} (a : FrameDet l I h Offer Inv c s) :
    HeadDet l I h Offer Inv c s := by
  obtain ⟨lt,t,k,r,p,q,f,b⟩ := a
  exact ⟨lt,t,k,r,p,q,f.1,b⟩

#print axioms FrameDet.head

theorem plain_det_of {c : Config}
    (w : ∃ c' t k qs, c' = succ l I h c ∧ qs = queries l I h c ∧ lex3 (rank l) c' c ∧
      Real l I Offer Inv c' t ∧ AtRootOffer Offer c' t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k qs ∧
      StepFrame h s t qs k ∧ k + c.L.steps ≤ c'.L.steps) : FrameDet l I h Offer Inv c s := by
  obtain ⟨c',t,k,qs,e,q,lt,r,x,p,tr,hf,b⟩ := w
  subst e; subst q
  exact ⟨lt,t,k,⟨r,x⟩,p,tr,hf.weaken (by omega),b⟩

#print axioms plain_det_of

theorem head_det_of {c : Config}
    (w : ∃ c' t k qs, c' = succ l I h c ∧ qs = queries l I h c ∧ lex3 (rank l) c' c ∧
      Real l I Offer Inv c' t ∧ AtRootOffer Offer c' t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k qs ∧
      HeadFrame s t ∧ k + c.L.steps ≤ c'.L.steps) : HeadDet l I h Offer Inv c s := by
  obtain ⟨c',t,k,qs,e,q,lt,r,x,p,tr,hf,b⟩ := w
  subst e; subst q
  exact ⟨lt,t,k,⟨r,x⟩,p,tr,hf,b⟩

theorem frame_det_of {c : Config}
    (w : ∃ c' t k qs, c' = succ l I h c ∧ qs = queries l I h c ∧ lex3 (rank l) c' c ∧
      Real l I Offer Inv c' t ∧ AtRootOffer Offer c' t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k qs ∧
      StepFrame h s t qs (c'.L.steps - c.L.steps) ∧ k + c.L.steps ≤ c'.L.steps) : FrameDet l I h Offer Inv c s := by
  obtain ⟨c',t,k,qs,e,q,lt,r,x,p,tr,hf,b⟩ := w
  subst e; subst q
  exact ⟨lt,t,k,⟨r,x⟩,p,tr,hf,b⟩

#print axioms frame_det_of

theorem det_seek_step_frame (at0 : AtSeek l I H s) (inv : Inv H L) (sh : Shape l H none)
    (B : Books l Inv) :
    FrameDet l I h Offer Inv ⟨H,.seek,L⟩ s := by
  obtain ⟨t,pl,hf,fin,rr⟩ := seek_rule_regs_frame at0
  obtain ⟨pre,trace⟩ := pl.quiet.sound h
  have keptFrame := hf
  have paid := StepFrame.ordinary h (pl).steps keptFrame.1 keptFrame.2
  have le := seekSteps_le l H
  have hs : seekSteps l H + L.steps ≤ (L.add head).steps := by
    rw [Ledger.steps_add]; simp only [head,Ledger.steps,fixedCost]; omega
  have act := at0.active
  generalize hc : seekCase l H = cs at fin rr
  cases cs with
  | full =>
    exact plain_det_of ⟨⟨H,.stopped,L.add head⟩,t,_,[],(by rw [succ_seek]; unfold seekNext; rw [hc]),rfl,lex3_snd rfl (by simp [rank,weight]),
      ⟨.inl fin,B.seekInv H L inv,trivial⟩,(fun _ e => absurd e (full_ne hc)),pre,trace,paid,hs⟩
  | tip =>
    exact plain_det_of ⟨⟨H,.tip,L.add head⟩,t,_,[],(by rw [succ_seek]; unfold seekNext; rw [hc]),rfl,lex3_snd rfl (by simp [rank,weight]),
      ⟨⟨⟨fin.1,act,fin.2.2⟩,fin.2.1,hc⟩,B.seekInv H L inv,sh⟩,(by intro e; cases e),pre,trace,paid,hs⟩
  | row =>
    exact plain_det_of ⟨⟨H,.row,L.add head⟩,t,_,[],(by rw [succ_seek]; unfold seekNext; rw [hc]),rfl,lex3_snd rfl (by simp [rank,weight]),
      ⟨⟨⟨fin.1,act,fin.2.2⟩,fin.2.1,hc,rr rfl⟩,B.seekInv H L inv,sh⟩,(by intro e; cases e),pre,trace,paid,hs⟩
  | descend =>
    refine plain_det_of ⟨⟨H.descend,.seek,L.add head⟩,t,_,[],(by rw [succ_seek]; unfold seekNext; rw [hc]),rfl,?_,
      ⟨fin,B.descendInv H L inv,sh.descend (descend_facts hc).1 (descend_facts hc).2⟩,(by intro e; cases e),pre,trace,paid,hs⟩
    exact lex3_thd (remaining_descend (l := l) (H := H)) rfl (descend_active act.1 act.2)

theorem det_seek_step_head (at0 : AtSeek l I H s) (inv : Inv H L) (sh : Shape l H none)
    (B : Books l Inv) :
    HeadDet l I h Offer Inv ⟨H,.seek,L⟩ s :=
  FrameDet.head (det_seek_step_frame at0 inv sh B)

#print axioms det_seek_step_frame

theorem det_match_step_frame (a : MatchAt l I H s li ri) (inv : Inv H L) (sh : Shape l H none)
    (B : Books l Inv) :
    FrameDet l I h Offer Inv ⟨H,.matched li ri,L⟩ s := by
  have hA := a.here.active.2
  have room := a.room
  by_cases d4 : 4 ≤ H.active
  · obtain ⟨t,k,tw,pre,trace,hf,cost,twe,res⟩ := a.run_frame d4 h
    refine frame_det_of ⟨⟨H.matched l li ri (h (pairQuery l I H li ri)) tw,.resume H.top.recs.length,
      L.add (body (7 * H.top.recs.length))⟩,t,k,_,
      (by rw [twe,succ_matched]; unfold matchedNext; rw [if_pos d4]),rfl,?_,
      ⟨res,B.matchInv H L li ri _ tw inv,
        sh.insert_update a.two (matchedFrame_length l H li ri _ tw) rfl rfl
          (fun e => absurd e (by omega))⟩,(by intro e; cases e),pre,trace,hf.weaken (by rw [Ledger.steps_add]; simp only [body,loopsOnly,Ledger.steps,fixedCost]; omega),?_⟩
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
    · obtain ⟨t,k,pre,trace,hf,cost,res⟩ := a.run_root_frame one h ok.1 ok.2
      have tagA : H.active / 2 = 1 →
          ((appendedFrame l H li ri v).recs.getD H.top.recs.length ⟨0,0,0,0,0,0⟩).tag.toNat < 128 := by
        intro h1
        have mr := modulus_root l
        rw [appended_recs,List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [oldRecs_len]),oldRecs_len,Nat.sub_self]
        simp only [List.getElem?_cons_zero,Option.getD_some,pairRec,BitVec.toNat_ofNat,h1]
        have := Nat.mod_lt (v.toNat % 2^120) mr.1
        omega
      refine frame_det_of ⟨⟨H.appended l li ri v,.resume H.top.recs.length,
        L.add (body (10 * (tagIdx H.top (H.label l v)).length + 5))⟩,t,k,_,
        (by rw [succ_matched]; unfold matchedNext
            rw [if_neg d4,if_pos (show Fresh l H (h (pairQuery l I H li ri)) from ok)]),rfl,?_,
        ⟨res,B.appendInv H L li ri v inv,
          sh.insert_update a.two (appended_len l H li ri v) rfl rfl tagA⟩,(by intro e; cases e),pre,trace,hf.weaken (by rw [Ledger.steps_add]; simp only [v,body,loopsOnly,Ledger.steps,fixedCost]; omega),?_⟩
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
      obtain ⟨t,k,pre,trace,hf,cost,res,pc⟩ := a.run_miss_frame one h dup
      refine frame_det_of ⟨⟨H,.stopped,L.add (loopsOnly 2627)⟩,t,k,_,
        (by rw [succ_matched]; unfold matchedNext
            rw [if_neg d4,if_neg (show ¬ Fresh l H (h (pairQuery l I H li ri)) from ok)]),rfl,lex3_snd rfl (by simp [rank,weight]),
        ⟨.inl ⟨res,pc⟩,B.missInv H L inv,trivial⟩,(fun _ e => absurd (show H.active = 1 from e) (by have := a.two; omega)),pre,trace,hf.weaken (by rw [Ledger.steps_add]; simp only [body,loopsOnly,Ledger.steps,fixedCost]; omega),?_⟩
      rw [Ledger.steps_add]; simp only [loopsOnly,Ledger.steps,fixedCost]; omega

#print axioms det_match_step_frame

theorem det_match_step_head (a : MatchAt l I H s li ri) (inv : Inv H L) (sh : Shape l H none)
    (B : Books l Inv) :
    HeadDet l I h Offer Inv ⟨H,.matched li ri,L⟩ s :=
  FrameDet.head (det_match_step_frame a inv sh B)

theorem det_tip_step_frame
    (tipInv : ∀ H L v tw, Inv H L → Inv (H.tipped l v tw) (L.add (body (7 * H.top.recs.length))))
    (re : Real l I Offer Inv ⟨H,.tip,L⟩ s) : FrameDet l I h Offer Inv ⟨H,.tip,L⟩ s := by
  obtain ⟨⟨here,pc,c⟩,inv,sh⟩ := re
  have a := TipAt.of_case here pc c
  have r := a.ready
  obtain ⟨t,z,k,tw,pre,trace,paid,cost,zpc,d,st0,sl,stored,twin⟩ :=
    SignerLog.Scan.PathWindow.tip_run_paid h r
  have md := (r.space.move d.frame).2.2
  have ex := exit_of r d st0 sl md stored
  have hf : HeadFrame s z := by
    intro q lo hi _
    have ha := a.here.active.2
    have low := lists_low ha.le
    have := LowerFrames.count_le l
    exact a.keepAt ex rfl q (by omega) (by rw [addr_lt ha]; omega)
      (.inl (by omega)) (fun i _ => by omega)
  have framed : StepFrame h s z (SignerLog.Scan.PathWindow.tipCalls l h s)
      (7 * H.top.recs.length + 106) := StepFrame.of_run hf (a.searchMemory ex) paid
  have tw' := twin_of r d st0 twin
  obtain ⟨twe,res⟩ := a.resume ex tw' zpc
  have hA := a.here.active.2
  refine frame_det_of ⟨⟨H.tipped l (Signer.Scan.Attached.Route.LowerCall.Tip.Draw.answer l h s) tw,.resume H.top.recs.length,
    L.add (body (7 * H.top.recs.length))⟩,z,k,_,(by rw [twe,a.answer]; rfl),a.calls,?_,⟨res,tipInv H L _ tw inv,
      sh.insert_update a.two (tipFrame_length l H _ tw) rfl rfl
        (fun e => absurd e (by have := a.tip; have := count_four l; omega))⟩,(by intro e; cases e),pre,trace,framed.weaken (by rw [Ledger.steps_add]; simp only [body,Ledger.steps,fixedCost]; omega),?_⟩
  · have := remaining_tipped (l := l) (H := H)
      (v := Signer.Scan.Attached.Route.LowerCall.Tip.Draw.answer l h s) (tw := tw) a.two hA a.room
    exact lex3_fst (show remaining l (H.tipped l (Signer.Scan.Attached.Route.LowerCall.Tip.Draw.answer l h s) tw) <
      remaining l H by omega)
  · have ds : Signer.Scan.Attached.Route.LowerCall.Tip.drawSteps l ≤ 60 := by
      cases l <;> decide
    have cost' : k ≤ Signer.Scan.Attached.Route.LowerCall.Tip.drawSteps l + (7 * H.top.recs.length + 30) := cost
    rw [Ledger.steps_add]; simp only [body,Ledger.steps,fixedCost]; omega

#print axioms det_tip_step_frame

theorem det_tip_step_head
    (tipInv : ∀ H L v tw, Inv H L → Inv (H.tipped l v tw) (L.add (body (7 * H.top.recs.length))))
    (re : Real l I Offer Inv ⟨H,.tip,L⟩ s) : HeadDet l I h Offer Inv ⟨H,.tip,L⟩ s :=
  FrameDet.head (det_tip_step_frame tipInv re)

theorem det_row_step_frame
    (advInv : ∀ H L, Inv H L → Inv H.advanced (L.add (rowBook (H.rowEnd - H.curIdx l))))
    (hitInv : ∀ H L i, Inv H L → i < H.rowEnd - H.curIdx l →
      Inv (H.cursored ((recAddr l H.other (H.curIdx l + i + 1)).truncate 32)) (L.add (rowBook (i + 1))))
    (re : Real l I Offer Inv ⟨H,.row,L⟩ s) (deep : 2 ≤ H.active) :
    FrameDet l I h Offer Inv ⟨H,.row,L⟩ s := by
  obtain ⟨⟨here,pc,hc,rr⟩,inv,sh⟩ := re
  change Shape l H none at sh
  have hA := here.active
  have one : H.active ≠ 1 := by omega
  have nf : ¬ capacity l H.active ≤ H.top.recs.length := by
    intro f; unfold seekCase at hc; rw [if_neg one,if_pos f] at hc; cases hc
  have nt : ¬ count l / 2 ≤ H.active := by
    intro f; unfold seekCase at hc; rw [if_neg one,if_neg nf,if_pos f] at hc; cases hc
  have join : H.active < count l / 2 := by omega
  have cz : H.top.cur ≠ 0 := row_cur hc
  have mk : H.made none H.active := (made_none H H.active).2 cz
  have room2 : (H.frame (2 * H.active)).recs.length ≤ capacity l (2 * H.active) :=
    here.real.room _ (by omega) (by omega)
  obtain ⟨dr,pr,bd⟩ := sh.row_facts (a := H.active) (by omega) join mk room2
  obtain ⟨c,c1,c2,ce⟩ := sh.cursor H.active (by omega) join cz
  have ho : H.other < count l := by unfold Heap.other; omega
  have rmO : (H.frame H.other).recs.length ≤ capacity l H.other :=
    here.real.room _ (by unfold Heap.other; omega) ho
  have cpr : H.rowEnd ≤ (H.frame H.other).recs.length := by
    have : (H.frame H.other).recs.length = H.rowEnd := pr
    omega
  have cle : c ≤ H.rowEnd := c2
  have cC : c ≤ capacity l H.other := by omega
  have ce' : H.top.cur = (recAddr l H.other c).truncate 32 := ce
  have ci := curIdx_eq ho cC ce'
  have fitO := lists_fit (l := l) ho
  have a : RowAt l I H s c := by
    refine ⟨here,pc,deep,join,by omega,rr.drawn,rr.partner,rr.step,rr.side,?_,dr,cle,cpr,bd⟩
    rw [rr.cursor,ce',ze_trunc _ (by rw [rec_toNat ho cC]; omega)]
  obtain ⟨t,k,pl,hf,out⟩ := a.run_det_frame
  obtain ⟨pre,trace⟩ := pl.quiet.sound h
  have keptFrame := hf
  have paid := StepFrame.ordinary h (pl).steps keptFrame.1 keptFrame.2
  have entry : RowEntry H none H.active := .inl ⟨rfl,rfl⟩
  rcases out with ⟨at1,hk,hne⟩ | ⟨i,hi,hlo,heq,m,hk⟩
  · have sh' : Shape l H.advanced none :=
      sh.advance entry (by omega) join mk (restate_next _ _ _)
        (by unfold Heap.advanced; rw [restate_self]; rfl) (by unfold Heap.advanced; rw [restate_self])
    refine plain_det_of ⟨⟨H.advanced,.seek,L.add (rowBook (H.rowEnd - c))⟩,t,k,[],
      (by rw [succ_row,if_pos deep,ci]; unfold rowNext
          rw [(firstHit_none _ _).2 (fun j hj => by simpa using hne j hj)]),rfl,?_,⟨at1,?_,sh'⟩,(by intro e; cases e),pre,trace,paid,?_⟩
    · have := remaining_advanced (l := l) (H := H) hA.1 join bd
      exact lex3_fst (show remaining l H.advanced < remaining l H by omega)
    · have := advInv H L inv; rwa [ci] at this
    · rw [Ledger.steps_add]; simp only [rowBook,Ledger.steps,fixedCost]; omega
  · have capO : c + i + 1 ≤ capacity l H.other := by omega
    have sh' : Shape l (H.cursored ((recAddr l H.other (c + i + 1)).truncate 32)) none :=
      sh.hit entry (by omega) join mk (restate_next _ _ _)
        (by unfold Heap.cursored; rw [restate_self]; rfl) (c := c + i + 1) (by omega)
        (by change c + i + 1 ≤ H.rowEnd; omega)
        (by unfold Heap.cursored; rw [restate_self]; rfl) (rec_trunc_ne ho capO)
    refine plain_det_of ⟨⟨H.cursored ((recAddr l H.other (c + i + 1)).truncate 32),
      .matched (H.hitLeft (c + i)) (H.hitRight (c + i)),L.add (rowBook (i + 1))⟩,t,k,[],
      (by rw [succ_row,if_pos deep,ci]; unfold rowNext
          rw [(firstHit_some _ _ _).2 ⟨hi,fun j hj => by simpa using hlo j hj,by simpa using heq⟩]),rfl,?_,
      ⟨m,?_,sh'⟩,(by intro e; cases e),pre,trace,paid,?_⟩
    · exact lex3_snd (remaining_cursored (l := l) H _) (by simp [rank,weight])
    · have := hitInv H L i inv (by rw [ci]; exact hi); rwa [ci] at this
    · rw [Ledger.steps_add]; simp only [rowBook,Ledger.steps,fixedCost]; omega

theorem det_row_step_head
    (advInv : ∀ H L, Inv H L → Inv H.advanced (L.add (rowBook (H.rowEnd - H.curIdx l))))
    (hitInv : ∀ H L i, Inv H L → i < H.rowEnd - H.curIdx l →
      Inv (H.cursored ((recAddr l H.other (H.curIdx l + i + 1)).truncate 32)) (L.add (rowBook (i + 1))))
    (re : Real l I Offer Inv ⟨H,.row,L⟩ s) (deep : 2 ≤ H.active) :
    HeadDet l I h Offer Inv ⟨H,.row,L⟩ s :=
  FrameDet.head (det_row_step_frame advInv hitInv re deep)

#print axioms det_row_step_frame

theorem det_resume_step_frame
    (advInv : ∀ H L, Inv H L → Inv H.popped.advanced (L.add (rowBook H.popped.rowEnd)))
    (hitInv : ∀ H L i, Inv H L → i < H.popped.rowEnd →
      Inv (H.popped.cursored ((recAddr l H.popped.other (i + 1)).truncate 32)) (L.add (rowBook (i + 1))))
    (re : Real l I Offer Inv ⟨H,.resume n,L⟩ s) (d4 : 4 ≤ H.active) :
    FrameDet l I h Offer Inv ⟨H,.resume n,L⟩ s := by
  obtain ⟨at0,inv,sh⟩ := re
  change AtResume l I H s n at at0
  change Shape l H (some n) at sh
  obtain ⟨two,dA,_,_,_⟩ := sh.resume_facts
  have hA2 := at0.active.2
  have ce := count_even l
  have a1 : 1 ≤ H.active / 2 := by omega
  have ja : H.active / 2 < count l / 2 := by omega
  have mk : H.made (some n) (H.active / 2) := .inr ⟨rfl,rfl⟩
  have entry : RowEntry H (some n) (H.active / 2) := .inr ⟨rfl,two,rfl⟩
  obtain ⟨u,pl0,pop,a⟩ := resume_row_frame at0 sh d4
  have bd := a.bound
  have pr := a.partners
  have ho := a.other_lt
  have rmO : (H.popped.frame H.popped.other).recs.length ≤ capacity l H.popped.other :=
    a.here.real.room _ (by unfold Heap.other; change 2 ≤ 2 * (H.active / 2) + _; omega) ho
  obtain ⟨t,k,pl,hf,out⟩ := a.run_det_frame
  obtain ⟨pre,trace⟩ := (pl0.trans pl).quiet.sound h
  have keptFrame := pop.trans hf
  have paid := StepFrame.ordinary h (pl0.trans pl).steps keptFrame.1 keptFrame.2
  rcases out with ⟨at1,hk,hne⟩ | ⟨i,hi,hlo,heq,m,hk⟩
  · have sh' : Shape l H.popped.advanced none :=
      sh.advance entry a1 ja mk (popped_next _ _ _)
        (by unfold Heap.advanced; rw [popped_self]; rfl) (by unfold Heap.advanced; rw [popped_self])
    refine plain_det_of ⟨⟨H.popped.advanced,.seek,L.add (rowBook H.popped.rowEnd)⟩,t,6 + k,[],
      (by rw [succ_resume,if_pos d4]; unfold rowNext
          rw [(firstHit_none _ _).2 (fun j hj => by simpa using hne j hj)]; rfl),rfl,?_,
      ⟨at1,advInv H L inv,sh'⟩,(by intro e; cases e),pre,trace,paid,?_⟩
    · have := remaining_advanced (l := l) (H := H.popped) a1 ja bd
      rw [remaining_popped] at this
      exact lex3_fst (show remaining l H.popped.advanced < remaining l H by omega)
    · rw [Ledger.steps_add]; simp only [rowBook,Ledger.steps,fixedCost]; omega
  · have e : (0 : ℕ) + i + 1 = i + 1 := by omega
    have capO : 0 + i + 1 ≤ capacity l H.popped.other := by omega
    have sh' : Shape l (H.popped.cursored ((recAddr l H.popped.other (0 + i + 1)).truncate 32)) none :=
      sh.hit entry (by omega) ja mk (popped_next _ _ _)
        (by unfold Heap.cursored; rw [popped_self]; rfl) (c := 0 + i + 1) (by omega)
        (by change 0 + i + 1 ≤ H.popped.rowEnd; omega)
        (by unfold Heap.cursored; rw [popped_self]; rfl) (rec_trunc_ne ho capO)
    refine plain_det_of ⟨⟨H.popped.cursored ((recAddr l H.popped.other (0 + i + 1)).truncate 32),
      .matched (H.popped.hitLeft (0 + i)) (H.popped.hitRight (0 + i)),L.add (rowBook (i + 1))⟩,
      t,6 + k,[],
      (by rw [succ_resume,if_pos d4]; unfold rowNext
          rw [(firstHit_some _ _ _).2 ⟨hi,fun j hj => by simpa using hlo j hj,by simpa using heq⟩]),rfl,?_,⟨m,?_,sh'⟩,(by intro e; cases e),pre,trace,paid,?_⟩
    · refine lex3_snd ?_ (by simp [rank,weight])
      change remaining l (H.popped.cursored _) = remaining l H
      rw [remaining_cursored,remaining_popped]
    · change Inv (H.popped.cursored ((recAddr l H.popped.other (0 + i + 1)).truncate 32)) _
      rw [e]; exact hitInv H L i inv (by omega)
    · rw [Ledger.steps_add]; simp only [rowBook,Ledger.steps,fixedCost]; omega

theorem det_resume_step_head
    (advInv : ∀ H L, Inv H L → Inv H.popped.advanced (L.add (rowBook H.popped.rowEnd)))
    (hitInv : ∀ H L i, Inv H L → i < H.popped.rowEnd →
      Inv (H.popped.cursored ((recAddr l H.popped.other (i + 1)).truncate 32)) (L.add (rowBook (i + 1))))
    (re : Real l I Offer Inv ⟨H,.resume n,L⟩ s) (d4 : 4 ≤ H.active) :
    HeadDet l I h Offer Inv ⟨H,.resume n,L⟩ s :=
  FrameDet.head (det_resume_step_frame advInv hitInv re d4)

#print axioms det_resume_step_frame

theorem det_root_row_step_frame
    (advInv : ∀ H L, Inv H L → Inv H.advanced (L.add (rowBook 0)))
    (hitInv : ∀ H L cu, Inv H L → Inv (H.cursored cu) (L.add (rowBook 0)))
    (offer : ∀ H t, RootHit l I H t → Offer H t)
    (re : Real l I Offer Inv ⟨H,.row,L⟩ s) (one : H.active = 1) :
    FrameDet l I h Offer Inv ⟨H,.row,L⟩ s := by
  obtain ⟨⟨here,pc,hc,rr⟩,inv,sh⟩ := re
  change Shape l H none at sh
  have t1 : H.top = H.frame 1 := by unfold Heap.top; rw [one]
  have hc2 : 1 < count l / 2 := by have := count_four l; omega
  have cz : (H.frame 1).cur ≠ 0 := t1 ▸ row_cur hc
  have mk : H.made none 1 := (made_none H 1).2 cz
  have room2 : (H.frame (2 * 1)).recs.length ≤ capacity l (2 * 1) :=
    here.real.room _ (by omega) (by have := count_four l; omega)
  obtain ⟨dr,_,bd⟩ := sh.row_facts (a := 1) le_rfl hc2 mk room2
  have sup1 : H.supplier = H.dr 1 := by unfold Heap.supplier Heap.dr; rw [t1,one]
  have oth1 : H.other = H.pa 1 := by unfold Heap.other Heap.pa; rw [t1,one]
  have a : RootAt l I H s :=
    ⟨here,pc,one,rr.drawn,rr.partner,rr.step,rr.side,by rw [sup1,t1]; exact dr,by rw [t1]; exact bd⟩
  have tag := sh.root.1 mk
  obtain ⟨U,x,V,split,ce⟩ := sh.root.2 cz
  have p23 : H.pa 1 = 2 ∨ H.pa 1 = 3 := by unfold Heap.pa; omega
  have pl : H.pa 1 < count l := by have := count_four l; omega
  have roomP := here.real.room _ (by omega) pl
  obtain ⟨d,ch⟩ := here.real.chains _ p23 _ tag
  rw [split] at ch
  have ch' := Chain.drop ch
  have xm : x ∈ tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag := by rw [split]; simp
  obtain ⟨xz,_⟩ := tagged_link pl roomP xm
  have slot : rootSlot s = x + 28 := by
    have sv : rootSaved s = x + 28 := by rw [a.saved,t1,ce,xz]
    have nz : rootSaved s ≠ 0 := by
      rw [a.saved,t1]
      intro e
      apply cz
      have := congrArg BitVec.toNat e
      simp only [BitVec.zeroExtend,BitVec.toNat_setWidth] at this
      have lt := (H.frame 1).cur.isLt
      have z64 : BitVec.toNat (0 : Word) = 0 := rfl
      have z : BitVec.toNat (0 : BitVec 32) = 0 := rfl
      apply BitVec.eq_of_toNat_eq
      rw [z]; omega
    unfold rootSlot; rw [if_neg nz,sv]
  rw [← slot] at ch'
  obtain ⟨t,k,pl0,hk,hf,out⟩ := a.run_frame ch'
  obtain ⟨pre,trace⟩ := pl0.quiet.sound h
  have keptFrame := hf
  have paid := StepFrame.ordinary h (pl0).steps keptFrame.1 keptFrame.2
  have entry : RowEntry H none 1 := .inl ⟨rfl,one.symm⟩
  have rn (st : ℕ) (cu : BitVec 32) : RowNext H (H.restate st cu) 1 := by
    have e := restate_next H st cu; rw [one] at e; exact e
  rcases out with ⟨xn,at1⟩ | ⟨y,W,xe,real,tpc,x4,x17,x18⟩
  · have sh' : Shape l H.advanced none :=
      sh.advance entry le_rfl hc2 mk (rn _ _)
        (by unfold Heap.advanced; rw [restate_one one]; show H.top.step + 1 = _; rw [t1])
        (by unfold Heap.advanced; rw [restate_one one])
    refine plain_det_of ⟨⟨H.advanced,.seek,L.add (rowBook 0)⟩,t,k,[],
      (by rw [succ_row,if_neg (by omega)]; unfold rootNext
          rw [rootRest_row pl roomP cz split ce,xn]; rfl),rfl,?_,⟨at1,advInv H L inv,sh'⟩,(by intro e; cases e),pre,trace,paid,?_⟩
    · have := remaining_advanced (l := l) (H := H) (by omega) (by rw [one]; exact hc2)
        (by rw [one,t1]; exact bd)
      exact lex3_fst (show remaining l H.advanced < remaining l H by omega)
    · rw [Ledger.steps_add]; simp only [rowBook,Ledger.steps,fixedCost]; omega
  · subst xe
    have split' : tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag = (U ++ [x]) ++ y :: W := by
      rw [split]; simp
    have ym : y ∈ tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag := by rw [split']; simp
    obtain ⟨_,ynz⟩ := tagged_link pl roomP ym
    have sh' : Shape l (H.cursored ((y + 28).truncate 32)) none :=
      sh.rootHit entry mk (rn _ _)
        (by unfold Heap.cursored; rw [restate_one one]; show H.top.step = _; rw [t1]) split'
        (by unfold Heap.cursored; rw [restate_one one]) ynz
    refine plain_det_of ⟨⟨H.cursored ((y + 28).truncate 32),.stopped,L.add (rowBook 0)⟩,t,k,[],
      (by rw [succ_row,if_neg (by omega)]; unfold rootNext
          rw [rootRest_row pl roomP cz split ce]; rfl),rfl,?_,
      ⟨.inr (offer _ t (a.hit ym real tpc x4 x17 x18 sh')),hitInv H L _ inv,trivial⟩,(fun _ _ => offer _ t (a.hit ym real tpc x4 x17 x18 sh')),pre,trace,paid,?_⟩
    · exact lex3_snd (remaining_cursored (l := l) H _) (by simp [rank,weight])
    · rw [Ledger.steps_add]; simp only [rowBook,Ledger.steps,fixedCost]; omega

theorem det_root_row_step_head
    (advInv : ∀ H L, Inv H L → Inv H.advanced (L.add (rowBook 0)))
    (hitInv : ∀ H L cu, Inv H L → Inv (H.cursored cu) (L.add (rowBook 0)))
    (offer : ∀ H t, RootHit l I H t → Offer H t)
    (re : Real l I Offer Inv ⟨H,.row,L⟩ s) (one : H.active = 1) :
    HeadDet l I h Offer Inv ⟨H,.row,L⟩ s :=
  FrameDet.head (det_root_row_step_frame advInv hitInv offer re one)

#print axioms det_root_row_step_frame

theorem det_root_resume_step_frame
    (advInv : ∀ H L, Inv H L → Inv H.popped.advanced (L.add (rowBook 0)))
    (hitInv : ∀ H L cu, Inv H L → Inv (H.popped.cursored cu) (L.add (rowBook 0)))
    (offer : ∀ H t, RootHit l I H t → Offer H t)
    (re : Real l I Offer Inv ⟨H,.resume n,L⟩ s) (low : H.active < 4) :
    FrameDet l I h Offer Inv ⟨H,.resume n,L⟩ s := by
  obtain ⟨at0,inv,sh⟩ := re
  change AtResume l I H s n at at0
  change Shape l H (some n) at sh
  obtain ⟨two,dA,c0,_,_⟩ := sh.resume_facts
  have hA := at0.active
  have half : H.active / 2 = 1 := by omega
  have hc2 : 1 < count l / 2 := by have := count_four l; omega
  have c4 := count_four l
  -- the pop to the root
  have pa := parent_addr at0.real at0.frame (by omega) hA.2
  have bb : (H.frame (H.active / 2)).step % 2 < 2 := Nat.mod_lt _ (by decide)
  have dA' : H.active = 2 * (H.active / 2) + (H.frame (H.active / 2)).step % 2 := dA.symm
  have sib : s.getReg .x4 ^^^ 64 = addr (H.pa (H.active / 2)) := by
    have e : addr H.active = addr (2 * (H.active / 2) + (H.frame (H.active / 2)).step % 2) :=
      congrArg addr dA'
    rw [at0.frame,e]
    exact sibling_addr (l := l) bb (by omega)
  have pl : H.pa (H.active / 2) < count l := by unfold Heap.pa; omega
  obtain ⟨u,run,upc,kp,x4,x9,x8,x13,x14,_⟩ := (LogHeap.Seek.shared l).resume at0.pc
    (by rw [at0.frame]; exact addr_span (l := l) hA.2) (by rw [pa]; exact addr_span (l := l) (by omega))
    (by rw [sib]; exact addr_span (l := l) pl)
  have pln := seek_plain run
  have real := (at0.real.congr kp.mem (keeps_kept kp)).popped
  have mk : H.made (some n) 1 := .inr ⟨rfl,half.symm⟩
  have room2 : (H.frame (2 * 1)).recs.length ≤ capacity l (2 * 1) := at0.real.room _ (by omega) (by omega)
  obtain ⟨dr,_,bd⟩ := sh.row_facts (a := 1) le_rfl hc2 mk room2
  have pt : H.popped.top = H.frame 1 := by rw [popped_top,half]
  have pact : H.popped.active = 1 := half
  have supE : H.popped.supplier = H.active := by
    unfold Heap.supplier; rw [popped_top]; exact dA'.symm
  have sup1 : H.popped.supplier = H.dr 1 := by unfold Heap.supplier Heap.dr; rw [pt,pact]
  have a : RootAt l I H.popped u := by
    refine ⟨⟨real,⟨by rw [pact],by rw [pact]; omega⟩,by rw [x4,pa]; rfl⟩,upc,pact,
      by rw [x9,at0.frame,supE],by rw [x8,sib]; rfl,
      by rw [x13,pa,step_word at0.real (by omega) (by omega)]; rfl,
      by rw [x14,pa,step_word at0.real (by omega) (by omega)]; rfl,
      by rw [sup1,pt]; exact dr,by rw [pt]; exact bd⟩
  -- the fresh entry: the head cell of the root tag's bucket
  have tag : H.rootTag < 128 := sh.root.1 mk
  have p23 : H.pa 1 = 2 ∨ H.pa 1 = 3 := by unfold Heap.pa; omega
  have pl1 : H.pa 1 < count l := by omega
  obtain ⟨d,ch⟩ := real.chains _ p23 _ tag
  have c01 : (H.frame 1).cur = 0 := by rw [← half]; exact c0
  have oth1 : H.popped.other = H.pa 1 := by unfold Heap.other Heap.pa; rw [pt,pact]
  have slot : rootSlot u = cell l (H.pa 1) H.rootTag := by
    have sv : rootSaved u = 0 := by rw [a.saved,pt,c01]; rfl
    have ptr : pointer u (u.getReg .x8 + 8) = LogHeap.heads l (H.pa 1) := by
      unfold pointer
      rw [a.partnerReg,oth1,(real.static _ (by omega) pl1).limit]
      refine ze_trunc _ ?_
      have := lists_fit (l := l) pl1
      rw [limit_nat pl1]; omega
    have lab : rootLabel u <<< (2 : Nat) = w (4 * H.rootTag) := by
      rw [a.label]
      have rp : H.popped.rootRec = H.rootRec := rfl
      rw [rp]
      apply BitVec.eq_of_toNat_eq
      unfold Heap.rootTag at tag ⊢
      rw [BitVec.toNat_shiftLeft,w,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
      simp only [BitVec.zeroExtend,BitVec.toNat_setWidth]
      omega
    unfold rootSlot
    rw [if_pos sv,ptr,lab]
    rfl
  have ch' : Chain u (rootSlot u) (tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag) d := by
    rw [slot]; exact ch
  obtain ⟨t,k,pl0,hk,hf,out⟩ := a.run_frame ch'
  obtain ⟨pre,trace⟩ := (pln.trans pl0).quiet.sound h
  have keptFrame := (SearchKeep.of_mem kp.mem).trans hf
  have paid := StepFrame.ordinary h (pln.trans pl0).steps keptFrame.1 keptFrame.2
  have entry : RowEntry H (some n) 1 := .inr ⟨rfl,two,half.symm⟩
  have rn (st : ℕ) (cu : BitVec 32) : RowNext H (H.popped.restate st cu) 1 := by
    have e := popped_next H st cu; rw [half] at e; exact e
  have po (st : ℕ) (cu : BitVec 32) : (H.popped.restate st cu).frame 1 = ⟨(H.frame 1).recs,st,cu⟩ := by
    have e := popped_self H st cu; rw [half] at e; exact e
  rcases out with ⟨xn,at1⟩ | ⟨y,W,xe,realT,tpc,x4',x17,x18⟩
  · have sh' : Shape l H.popped.advanced none :=
      sh.advance entry le_rfl hc2 mk (rn _ _)
        (by unfold Heap.advanced; rw [po]; show H.popped.top.step + 1 = _; rw [pt])
        (by unfold Heap.advanced; rw [po])
    refine plain_det_of ⟨⟨H.popped.advanced,.seek,L.add (rowBook 0)⟩,t,6 + k,[],
      (by rw [succ_resume,if_neg (by omega)]; unfold rootNext
          rw [rootRest_zero (H := H.popped) c01,show H.popped.rootChain l = [] from xn]; rfl),rfl,?_,
      ⟨at1,advInv H L inv,sh'⟩,(by intro e; cases e),pre,trace,paid,?_⟩
    · have := remaining_advanced (l := l) (H := H.popped) (by rw [pact]) (by rw [pact]; exact hc2)
        (by rw [pact,pt]; exact bd)
      rw [remaining_popped] at this
      exact lex3_fst (show remaining l H.popped.advanced < remaining l H by omega)
    · rw [Ledger.steps_add]; simp only [rowBook,Ledger.steps,fixedCost]; omega
  · have split' : tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag = [] ++ y :: W := by
      rw [xe]; rfl
    have ym : y ∈ tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag := by rw [xe]; simp
    have roomP := at0.real.room _ (by omega) pl1
    obtain ⟨_,ynz⟩ := tagged_link pl1 roomP ym
    have sh' : Shape l (H.popped.cursored ((y + 28).truncate 32)) none :=
      sh.rootHit entry mk (rn _ _)
        (by unfold Heap.cursored; rw [po]; show H.popped.top.step = _; rw [pt]) split'
        (by unfold Heap.cursored; rw [po]) ynz
    have ym' : y ∈ tagged l (H.popped.frame (H.popped.pa 1)) (H.popped.pa 1) H.popped.rootTag := ym
    refine plain_det_of ⟨⟨H.popped.cursored ((y + 28).truncate 32),.stopped,L.add (rowBook 0)⟩,t,6 + k,[],
      (by rw [succ_resume,if_neg (by omega)]; unfold rootNext
          rw [rootRest_zero (H := H.popped) c01,show H.popped.rootChain l = y :: W from xe]; rfl),rfl,?_,
      ⟨.inr (offer _ t (a.hit ym' realT tpc x4' x17 x18 sh')),hitInv H L _ inv,trivial⟩,(fun _ _ => offer _ t (a.hit ym' realT tpc x4' x17 x18 sh')),pre,trace,paid,?_⟩
    · refine lex3_snd ?_ (by simp [rank,weight])
      change remaining l (H.popped.cursored _) = remaining l H
      rw [remaining_cursored,remaining_popped]
    · rw [Ledger.steps_add]; simp only [rowBook,Ledger.steps,fixedCost]; omega

theorem det_root_resume_step_head
    (advInv : ∀ H L, Inv H L → Inv H.popped.advanced (L.add (rowBook 0)))
    (hitInv : ∀ H L cu, Inv H L → Inv (H.popped.cursored cu) (L.add (rowBook 0)))
    (offer : ∀ H t, RootHit l I H t → Offer H t)
    (re : Real l I Offer Inv ⟨H,.resume n,L⟩ s) (low : H.active < 4) :
    HeadDet l I h Offer Inv ⟨H,.resume n,L⟩ s :=
  FrameDet.head (det_root_resume_step_frame advInv hitInv offer re low)

#print axioms det_root_resume_step_frame

/-- The root pair of a hit is a function of the heap: two `RootHit` states of one heap hold the
same `x17` and `x18`. -/
theorem RootHit.same {I₁ I₂ : Inputs} {t₁ t₂ : MachineState} (r₁ : RootHit l I₁ H t₁)
    (r₂ : RootHit l I₂ H t₂) :
    t₁.getReg .x17 = t₂.getReg .x17 ∧ t₁.getReg .x18 = t₂.getReg .x18 := by
  obtain ⟨y₁,m₁,c₁,a₁,b₁⟩ := r₁.partner
  obtain ⟨y₂,m₂,c₂,a₂,b₂⟩ := r₂.partner
  have c4 := count_four l
  have pl : H.pa 1 < count l := by unfold Heap.pa; omega
  have room := r₁.real.room _ (by unfold Heap.pa; omega) pl
  have e := link_inj pl room m₁ m₂ (c₁.symm.trans c₂)
  subst e
  exact ⟨a₁.trans a₂.symm,b₁.trans b₂.symm⟩

theorem step_frame (B : Books l Inv) (offer : ∀ H t, RootHit l I H t → Offer H t)
    (c : Config) (s : MachineState) (r : RealS l I Offer Inv c s)
    (nd : c.phase ≠ .stopped) : FrameDet l I h Offer Inv c s := by
    rcases c with ⟨H,ph,L⟩
    rcases r with ⟨⟨pr,inv,sh⟩,_⟩
    cases ph with
    | seek => exact det_seek_step_frame pr inv sh B
    | tip => exact det_tip_step_frame B.tipInv ⟨pr,inv,sh⟩
    | row =>
      by_cases d : 2 ≤ H.active
      · exact det_row_step_frame B.rowAdv B.rowHit ⟨pr,inv,sh⟩ d
      · have a1 : 1 ≤ H.active := pr.1.active.1
        exact det_root_row_step_frame B.rootAdv B.rootHit offer ⟨pr,inv,sh⟩ (by omega)
    | matched li ri => exact det_match_step_frame pr inv sh B
    | resume n =>
      by_cases d : 4 ≤ H.active
      · exact det_resume_step_frame B.resAdv B.resHit ⟨pr,inv,sh⟩ d
      · exact det_root_resume_step_frame B.rootResAdv B.rootResHit offer ⟨pr,inv,sh⟩ (by omega)
    | stopped => exact absurd rfl nd

#print axioms step_frame

/-- One nonterminal step preserves the saved words on its actual prefix. -/
theorem head_step (B : Books l Inv) (offer : ∀ H t, RootHit l I H t → Offer H t)
    (c : Config) (s : MachineState) (r : RealS l I Offer Inv c s)
    (nd : c.phase ≠ .stopped) : HeadDet l I h Offer Inv c s :=
  FrameDet.head (step_frame B offer c s r nd)

/-- Every realized step preserves or increases each nonroot frame's search position. -/
theorem successor_nonroot_cursor_mono (c : Config) (real : Real l I Offer Inv c s)
    {j : ℕ} (nonroot : 2 ≤ j) : frameCursorLe (c.H.frame j) ((succ l I h c).H.frame j) := by
  rcases c with ⟨H, ph, L⟩
  cases ph with
  | seek =>
    simp only [succ, seekNext]
    split <;> exact frame_cursor_le_refl _
  | stopped => exact frame_cursor_le_refl _
  | tip =>
    simp only [succ, Heap.tipped]
    exact updated_frame_cursor_le H _ j rfl rfl
  | matched li ri =>
    simp only [succ, matchedNext]
    split
    · simp only [Heap.matched]
      exact updated_frame_cursor_le H _ j rfl rfl
    · split
      · simp only [Heap.appended]
        exact updated_frame_cursor_le H _ j rfl rfl
      · exact frame_cursor_le_refl _
  | row =>
    obtain ⟨⟨here, _, seek, _⟩, _, shape⟩ := real
    change Shape l H none at shape
    have active := here.active
    rw [succ_row]
    by_cases deep : 2 ≤ H.active
    · rw [if_pos deep]
      have one : H.active ≠ 1 := by omega
      have notFull : ¬ capacity l H.active ≤ H.top.recs.length := by
        intro full
        unfold seekCase at seek
        rw [if_neg one, if_pos full] at seek
        cases seek
      have join : H.active < count l / 2 := by
        by_contra outside
        unfold seekCase at seek
        rw [if_neg one, if_neg notFull, if_pos (by omega : count l / 2 ≤ H.active)] at seek
        cases seek
      have partner : H.other < count l := by unfold Heap.other; omega
      have partnerDeep : 2 ≤ H.other := by unfold Heap.other; omega
      have partners : (H.frame H.other).recs.length = H.rowEnd :=
        shape.partner H.active active.1 join
      have room : H.rowEnd ≤ capacity l H.other := by
        rw [← partners]
        exact here.real.room H.other partnerDeep partner
      obtain ⟨c, _, inside, saved⟩ := shape.cursor H.active deep join (row_cur seek)
      have cap : c ≤ capacity l H.other := inside.trans room
      have cur := curIdx_eq (l := l) partner cap saved
      exact rowNext_frame_cursor_le l H (H.curIdx l) L j partner room
        (.inr (by rw [cur]; exact saved))
    · rw [if_neg deep]
      exact rootNext_other_cursor_le l H L (by omega)
  | resume opened =>
    obtain ⟨atResume, _, shape⟩ := real
    change AtResume l I H s opened at atResume
    change Shape l H (some opened) at shape
    rw [succ_resume]
    have active := atResume.active
    by_cases deep : 4 ≤ H.active
    · rw [if_pos deep]
      obtain ⟨u, _, _, row⟩ := resume_row_frame atResume shape deep
      have saved : H.popped.top.cur = 0 := shape.resume_facts.2.2.1
      have room := row.partners.trans (row.here.real.room _ row.other_two row.other_lt)
      exact rowNext_frame_cursor_le l H.popped 0 L j row.other_lt room (.inl saved)
    · rw [if_neg deep]
      have root : H.popped.active = 1 := by unfold Heap.popped; omega
      exact rootNext_other_cursor_le l H.popped L (by omega)

/-- The nonroot frame order is nondecreasing along every realized finite search prefix. -/
theorem orbit_nonroot_cursor_mono (B : Books l Inv)
    (offer : ∀ H t, RootHit l I H t → Offer H t)
    (c : Config) (n : ℕ) (real : RealS l I Offer Inv c s) {j : ℕ} (nonroot : 2 ≤ j) :
    frameCursorLe (c.H.frame j) (((succ l I h)^[n] c).H.frame j) := by
  induction n generalizing c s with
  | zero => exact frame_cursor_le_refl _
  | succ n ih =>
    have nextReal : ∃ t, RealS l I Offer Inv (succ l I h c) t := by
      by_cases done : c.phase = .stopped
      · refine ⟨s, ?_⟩
        have step : succ l I h c = c := by
          rcases c with ⟨H, ph, L⟩
          change ph = .stopped at done
          subst ph
          rfl
        rw [step]
        exact real
      · obtain ⟨_, t, _, next, _, _, _, _⟩ := head_step (h := h) B offer c s real done
        exact ⟨t, next⟩
    obtain ⟨t, next⟩ := nextReal
    rw [Function.iterate_succ_apply]
    exact frame_cursor_le_trans (successor_nonroot_cursor_mono (h := h) c real.1 nonroot)
      (ih (c := succ l I h c) (s := t) next)

#print axioms successor_nonroot_cursor_mono
#print axioms orbit_nonroot_cursor_mono

theorem det_seek_step (at0 : AtSeek l I H s) (inv : Inv H L) (sh : Shape l H none)
    (B : Books l Inv) :
    Det l I h Offer Inv ⟨H,.seek,L⟩ s :=
  HeadDet.forget (det_seek_step_head at0 inv sh B)

theorem det_match_step (a : MatchAt l I H s li ri) (inv : Inv H L) (sh : Shape l H none)
    (B : Books l Inv) :
    Det l I h Offer Inv ⟨H,.matched li ri,L⟩ s :=
  HeadDet.forget (det_match_step_head a inv sh B)

theorem det_tip_step
    (tipInv : ∀ H L v tw, Inv H L → Inv (H.tipped l v tw) (L.add (body (7 * H.top.recs.length))))
    (re : Real l I Offer Inv ⟨H,.tip,L⟩ s) : Det l I h Offer Inv ⟨H,.tip,L⟩ s :=
  HeadDet.forget (det_tip_step_head tipInv re)

theorem det_row_step
    (advInv : ∀ H L, Inv H L → Inv H.advanced (L.add (rowBook (H.rowEnd - H.curIdx l))))
    (hitInv : ∀ H L i, Inv H L → i < H.rowEnd - H.curIdx l →
      Inv (H.cursored ((recAddr l H.other (H.curIdx l + i + 1)).truncate 32)) (L.add (rowBook (i + 1))))
    (re : Real l I Offer Inv ⟨H,.row,L⟩ s) (deep : 2 ≤ H.active) :
    Det l I h Offer Inv ⟨H,.row,L⟩ s :=
  HeadDet.forget (det_row_step_head advInv hitInv re deep)

theorem det_resume_step
    (advInv : ∀ H L, Inv H L → Inv H.popped.advanced (L.add (rowBook H.popped.rowEnd)))
    (hitInv : ∀ H L i, Inv H L → i < H.popped.rowEnd →
      Inv (H.popped.cursored ((recAddr l H.popped.other (i + 1)).truncate 32)) (L.add (rowBook (i + 1))))
    (re : Real l I Offer Inv ⟨H,.resume n,L⟩ s) (d4 : 4 ≤ H.active) :
    Det l I h Offer Inv ⟨H,.resume n,L⟩ s :=
  HeadDet.forget (det_resume_step_head advInv hitInv re d4)

theorem det_root_row_step
    (advInv : ∀ H L, Inv H L → Inv H.advanced (L.add (rowBook 0)))
    (hitInv : ∀ H L cu, Inv H L → Inv (H.cursored cu) (L.add (rowBook 0)))
    (offer : ∀ H t, RootHit l I H t → Offer H t)
    (re : Real l I Offer Inv ⟨H,.row,L⟩ s) (one : H.active = 1) :
    Det l I h Offer Inv ⟨H,.row,L⟩ s :=
  HeadDet.forget (det_root_row_step_head advInv hitInv offer re one)

theorem det_root_resume_step
    (advInv : ∀ H L, Inv H L → Inv H.popped.advanced (L.add (rowBook 0)))
    (hitInv : ∀ H L cu, Inv H L → Inv (H.popped.cursored cu) (L.add (rowBook 0)))
    (offer : ∀ H t, RootHit l I H t → Offer H t)
    (re : Real l I Offer Inv ⟨H,.resume n,L⟩ s) (low : H.active < 4) :
    Det l I h Offer Inv ⟨H,.resume n,L⟩ s :=
  HeadDet.forget (det_root_resume_step_head advInv hitInv offer re low)

/-- The deterministic phase system of one search. -/
noncomputable def detPhases (B : Books l Inv) (offer : ∀ H t, RootHit l I H t → Offer H t) :
    DetPhases l h where
  C := Config
  Real := RealS l I Offer Inv
  Done := fun c => c.phase = .stopped
  lt := lex3 (rank l)
  wf := lex3_wf (rank l)
  spent := fun c => c.L.steps
  next := succ l I h
  calls := queries l I h
  rule := by
    rintro ⟨H,ph,L⟩ s ⟨⟨pr,inv,sh⟩,_⟩ nd
    cases ph with
    | seek => exact det_seek_step pr inv sh B
    | tip => exact det_tip_step B.tipInv ⟨pr,inv,sh⟩
    | row =>
      by_cases d : 2 ≤ H.active
      · exact det_row_step B.rowAdv B.rowHit ⟨pr,inv,sh⟩ d
      · have a1 : 1 ≤ H.active := pr.1.active.1
        exact det_root_row_step B.rootAdv B.rootHit offer ⟨pr,inv,sh⟩ (by omega)
    | matched li ri => exact det_match_step pr inv sh B
    | resume n =>
      by_cases d : 4 ≤ H.active
      · exact det_resume_step B.resAdv B.resHit ⟨pr,inv,sh⟩ d
      · exact det_root_resume_step B.rootResAdv B.rootResHit offer ⟨pr,inv,sh⟩ (by omega)
    | stopped => exact absurd rfl nd

/-- Keep the starting state fixed throughout the existing phase induction. -/
noncomputable def headPhases (start : MachineState) (B : Books l Inv)
    (offer : ∀ H t, RootHit l I H t → Offer H t) : DetPhases l h where
  C := Config
  Real := fun c t => RealS l I Offer Inv c t ∧ HeadFrame start t
  Done := fun c => c.phase = .stopped
  lt := lex3 (rank l)
  wf := lex3_wf (rank l)
  spent := fun c => c.L.steps
  next := succ l I h
  calls := queries l I h
  rule c s r nd := by
    obtain ⟨lt,t,k,real,pre,tr,hf,cost⟩ := head_step (h := h) B offer c s r.1 nd
    exact ⟨lt,t,k,⟨real,r.2.trans hf⟩,pre,tr,cost⟩

/-- The queries of the first `n` steps from `c`: `queries (succ^[m] c)` for `m < n`, in order. -/
noncomputable def trail (l : Layer) (I : Inputs) (h : Hash) : Config → ℕ → List Query
  | _, 0 => []
  | c, n + 1 => queries l I h c ++ trail l I h (succ l I h c) n

/-- Replaying the issued answers fixes the finite orbit endpoint and its whole ordered trail. -/
theorem trail_replay_of_agreement {h' : Hash} (c : Config) (n : ℕ)
    (agree : ∀ q ∈ trail l I h c n, h' q = h q) :
    (succ l I h')^[n] c = (succ l I h)^[n] c ∧
      trail l I h' c n = trail l I h c n := by
  induction n generalizing c with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have first : ∀ q ∈ queries l I h c, h' q = h q := by
      intro q present
      apply agree q
      exact List.mem_append_left _ present
    obtain ⟨step, calls⟩ := phase_replay_of_agreement c first
    have rest : ∀ q ∈ trail l I h (succ l I h c) n, h' q = h q := by
      intro q present
      apply agree q
      exact List.mem_append_right _ present
    obtain ⟨endpoint, tail⟩ := ih (succ l I h c) rest
    exact ⟨by simpa only [Function.iterate_succ_apply, step] using endpoint,
      by simp only [trail, step, calls, tail]⟩

/-- The assigned ordinals of the first phases of the same orbit as `trail`. -/
noncomputable def drawTrail (l : Layer) (I : Inputs) (h : Hash) : Config → ℕ → List DrawOrdinal
  | _, 0 => []
  | c, n + 1 => drawOrdinals l c ++ drawTrail l I h (succ l I h c) n

theorem trail_length_drawTrail (c : Config) (n : ℕ) :
    (trail l I h c n).length = (drawTrail l I h c n).length := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [trail, drawTrail, List.length_append, queries_length_drawOrdinals, ih]

private theorem drawTrail_nil_of_stopped (c : Config) (stopped : c.phase = .stopped) (n : ℕ) :
    drawTrail l I h c n = [] := by
  rcases c with ⟨H, phase, L⟩
  change phase = .stopped at stopped
  subst phase
  induction n with
  | zero => rfl
  | succ n ih => simp only [drawTrail, drawOrdinals, succ, List.nil_append, ih]

theorem drawTrail_rank_ge (c : Config) (n : ℕ) {o : DrawOrdinal}
    (member : o ∈ drawTrail l I h c n) : (c.H.frame o.frame).recs.length ≤ o.rank := by
  induction n generalizing c with
  | zero => simp [drawTrail] at member
  | succ n ih =>
    change o ∈ drawOrdinals l c ++ drawTrail l I h (succ l I h c) n at member
    rcases List.mem_append.mp member with here | later
    · obtain ⟨frame, rank⟩ := draw_ordinal_frame_rank l c here
      rw [frame, rank] <;> exact le_rfl
    · exact (successor_frame_length_mono (I := I) (h := h) c o.frame).trans (ih (c := succ l I h c) later)

theorem drawTrail_nodup (c : Config) (n : ℕ) : (drawTrail l I h c n).Nodup := by
  induction n generalizing c with
  | zero => exact List.nodup_nil
  | succ n ih =>
    have head : (drawOrdinals l c).Nodup := by
      rcases c with ⟨H, ph, L⟩
      cases ph <;> cases l <;> simp [drawOrdinals]
    change (drawOrdinals l c ++ drawTrail l I h (succ l I h c) n).Nodup
    refine List.nodup_append.mpr ⟨head, ih _, ?_⟩
    intro first firstMem later laterMem eq
    subst later
    rcases draw_ordinal_lt_next_or_stopped (I := I) (h := h) c firstMem with grew | stopped
    · exact (not_lt_of_ge (drawTrail_rank_ge _ _ laterMem)) grew
    · rw [drawTrail_nil_of_stopped _ stopped] at laterMem
      cases laterMem

/-- The installed step realizes the next heap, so every assigned prefix ordinal is in range. -/
theorem drawTrail_in_range (B : Books l Inv) (offer : ∀ H t, RootHit l I H t → Offer H t)
    (c : Config) (n : ℕ) (r : RealS l I Offer Inv c s) {o : DrawOrdinal}
    (member : o ∈ drawTrail l I h c n) : o.InRange l := by
  induction n generalizing c s with
  | zero => simp [drawTrail] at member
  | succ n ih =>
    by_cases stopped : c.phase = .stopped
    · rw [drawTrail_nil_of_stopped _ stopped] at member
      cases member
    change o ∈ drawOrdinals l c ++ drawTrail l I h (succ l I h c) n at member
    rcases List.mem_append.mp member with here | later
    · exact draw_ordinal_in_range r here
    · obtain ⟨_, t, _, next, _, _, _, _⟩ := head_step (h := h) B offer c s r stopped
      exact ih (c := succ l I h c) (s := t) next later

theorem trail_eq (B : Books l Inv) (offer : ∀ H t, RootHit l I H t → Offer H t) (c : Config) (n : ℕ) :
    (detPhases (I := I) (h := h) B offer).trail c n = trail l I h c n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact congrArg (queries l I h c ++ ·) (ih (succ l I h c))

theorem stopped_out {c : Config} (d : c.phase = .stopped) (r : RealS l I Offer Inv c t) :
    ((Realizes l I c.H t ∧ t.pc = LogHeads.missPC l ∧ c.H.active ≠ 1) ∨ Offer c.H t) ∧
      Inv c.H c.L := by
  obtain ⟨r,x⟩ := r
  rcases c with ⟨H,ph,L⟩
  change ph = .stopped at d
  subst d
  refine ⟨?_,r.2.1⟩
  by_cases a1 : H.active = 1
  · exact .inr (x rfl a1)
  · rcases r.1 with m | o
    · exact .inl ⟨m.1,m.2,a1⟩
    · exact .inr o

/-- The end of one search: a Miss away from the root, or a root hit. -/
def Outcome (l : Layer) (I : Inputs) (H : Heap) (t : MachineState) : Prop :=
  (Realizes l I H t ∧ t.pc = LogHeads.missPC l ∧ H.active ≠ 1) ∨ RootHit l I H t

/-- Two ends at one heap: both Miss, or both root hits with the same pair. -/
theorem Outcome.sync {I₁ I₂ : Inputs} {t₁ t₂ : MachineState} (o₁ : Outcome l I₁ H t₁)
    (o₂ : Outcome l I₂ H t₂) :
    (t₁.pc = LogHeads.missPC l ∧ t₂.pc = LogHeads.missPC l) ∨
      (RootHit l I₁ H t₁ ∧ RootHit l I₂ H t₂ ∧
        t₁.getReg .x17 = t₂.getReg .x17 ∧ t₁.getReg .x18 = t₂.getReg .x18) := by
  rcases o₁ with ⟨_,m₁,a₁⟩ | r₁ <;> rcases o₂ with ⟨_,m₂,a₂⟩ | r₂
  · exact .inl ⟨m₁,m₂⟩
  · exact absurd r₂.act a₁
  · exact absurd r₁.act a₂
  · exact .inr ⟨r₁,r₂,RootHit.same r₁ r₂⟩

/-- One search from a seek, deterministic form: the end configuration is `succ^[n]` of the start,
`n` the first stopping index, and the trace is `trail l I h c n`. -/
theorem search_det (B : Books l Inv) (at0 : AtSeek l I H s) (inv : Inv H L) (sh : Shape l H none) :
    ∃ n t k, ((succ l I h)^[n] ⟨H,.seek,L⟩).phase = .stopped ∧
      (∀ m < n, ((succ l I h)^[m] ⟨H,.seek,L⟩).phase ≠ .stopped) ∧
      Outcome l I ((succ l I h)^[n] ⟨H,.seek,L⟩).H t ∧
      Inv ((succ l I h)^[n] ⟨H,.seek,L⟩).H ((succ l I h)^[n] ⟨H,.seek,L⟩).L ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (trail l I h ⟨H,.seek,L⟩ n) ∧
      k + L.steps ≤ ((succ l I h)^[n] ⟨H,.seek,L⟩).L.steps := by
  obtain ⟨n,t,k,dn,mn,r,p,tr,b⟩ :=
    (detPhases (I := I) (h := h) (Offer := RootHit l I) B (fun _ _ x => x)).run ⟨H,.seek,L⟩ s
      ⟨⟨at0,inv,sh⟩,fun e => by cases e⟩
  obtain ⟨o,iv⟩ := stopped_out dn r
  exact ⟨n,t,k,dn,mn,o,iv,p,by rw [← trail_eq B (fun _ _ x => x)]; exact tr,b⟩

theorem head_trail_eq (start : MachineState) (B : Books l Inv) (offer : ∀ H t, RootHit l I H t → Offer H t) (c : Config) (n : ℕ) :
    (headPhases (I := I) (h := h) start B offer).trail c n = trail l I h c n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact congrArg (queries l I h c ++ ·) (ih (succ l I h c))

/-- The deterministic search with the aligned saved-word frame. -/
theorem search_det_head (B : Books l Inv) (at0 : AtSeek l I H s) (inv : Inv H L) (sh : Shape l H none) :
    ∃ n t k, ((succ l I h)^[n] ⟨H,.seek,L⟩).phase = .stopped ∧
      (∀ m < n, ((succ l I h)^[m] ⟨H,.seek,L⟩).phase ≠ .stopped) ∧
      Outcome l I ((succ l I h)^[n] ⟨H,.seek,L⟩).H t ∧
      Inv ((succ l I h)^[n] ⟨H,.seek,L⟩).H ((succ l I h)^[n] ⟨H,.seek,L⟩).L ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (trail l I h ⟨H,.seek,L⟩ n) ∧
      HeadFrame s t ∧ k + L.steps ≤ ((succ l I h)^[n] ⟨H,.seek,L⟩).L.steps := by
  obtain ⟨n,t,k,dn,mn,⟨r,hf⟩,p,tr,b⟩ :=
    (headPhases (I := I) (h := h) (Offer := RootHit l I) s B (fun _ _ x => x)).run ⟨H,.seek,L⟩ s
      ⟨⟨⟨at0,inv,sh⟩,fun e => by cases e⟩,fun _ _ _ _ => rfl⟩
  obtain ⟨o,iv⟩ := stopped_out dn r
  exact ⟨n,t,k,dn,mn,o,iv,p,by rw [← head_trail_eq s B (fun _ _ x => x)]; exact tr,hf,b⟩

/-- Two realizations of one seek configuration: the same stopping index, end configuration and
query list, and the same end case (both Miss, or both root hits with the same pair); separate end
states, lengths and step bounds. -/
theorem search_pair (B : Books l Inv) {s₁ s₂ : MachineState} (at₁ : AtSeek l I H s₁)
    (at₂ : AtSeek l I H s₂) (inv : Inv H L) (sh : Shape l H none) :
    ∃ n t₁ k₁ t₂ k₂, ((succ l I h)^[n] ⟨H,.seek,L⟩).phase = .stopped ∧
      Outcome l I ((succ l I h)^[n] ⟨H,.seek,L⟩).H t₁ ∧
      Outcome l I ((succ l I h)^[n] ⟨H,.seek,L⟩).H t₂ ∧
      ((t₁.pc = LogHeads.missPC l ∧ t₂.pc = LogHeads.missPC l) ∨
        (RootHit l I ((succ l I h)^[n] ⟨H,.seek,L⟩).H t₁ ∧
          RootHit l I ((succ l I h)^[n] ⟨H,.seek,L⟩).H t₂ ∧
          t₁.getReg .x17 = t₂.getReg .x17 ∧ t₁.getReg .x18 = t₂.getReg .x18)) ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s₁ t₁ k₁ ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s₁ t₁ k₁ (trail l I h ⟨H,.seek,L⟩ n) ∧
      k₁ + L.steps ≤ ((succ l I h)^[n] ⟨H,.seek,L⟩).L.steps ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s₂ t₂ k₂ ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s₂ t₂ k₂ (trail l I h ⟨H,.seek,L⟩ n) ∧
      k₂ + L.steps ≤ ((succ l I h)^[n] ⟨H,.seek,L⟩).L.steps := by
  obtain ⟨n,dn,⟨t₁,k₁,r₁,p₁,tr₁,b₁⟩,⟨t₂,k₂,r₂,p₂,tr₂,b₂⟩⟩ :=
    (detPhases (I := I) (h := h) (Offer := RootHit l I) B (fun _ _ x => x)).pair ⟨H,.seek,L⟩
      (s₁ := s₁) (s₂ := s₂) ⟨⟨at₁,inv,sh⟩,fun e => by cases e⟩ ⟨⟨at₂,inv,sh⟩,fun e => by cases e⟩
  rw [trail_eq B (fun _ _ x => x)] at tr₁ tr₂
  have o₁ := (stopped_out dn r₁).1
  have o₂ := (stopped_out dn r₂).1
  exact ⟨n,t₁,k₁,t₂,k₂,dn,o₁,o₂,Outcome.sync o₁ o₂,p₁,tr₁,b₁,p₂,tr₂,b₂⟩

#print axioms headPhases
#print axioms HeadDet.forget
#print axioms head_det_of
#print axioms head_step
#print axioms queries_length_drawOrdinals
#print axioms phase_replay_of_agreement
#print axioms trail_replay_of_agreement
#print axioms trail_length_drawTrail
#print axioms drawTrail_nodup
#print axioms draw_ordinal_in_range
#print axioms drawTrail_in_range
#print axioms head_trail_eq
#print axioms search_det_head
#print axioms search_det
#print axioms search_pair
#print axioms det_seek_step
#print axioms det_seek_step_head
#print axioms det_match_step
#print axioms det_match_step_head
#print axioms det_tip_step
#print axioms det_tip_step_head
#print axioms det_row_step
#print axioms det_row_step_head
#print axioms det_resume_step
#print axioms det_resume_step_head
#print axioms det_root_row_step
#print axioms det_root_row_step_head
#print axioms det_root_resume_step
#print axioms det_root_resume_step_head

end Alias29.U2752.LogHeap.Logical.Traverse
