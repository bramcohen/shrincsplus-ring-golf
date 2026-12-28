import SignRowsReplay2752

/-!
`RowsCover2752` from the replay half and a tail-only row cover.

`TailRows`: at a ready table, a selected place has a `FreshRetry.Visit` whose failures cover every
stop on the frame at a stage in the place's fresh tail (`≤` its stratum; any stage when fresh).
This is the law side, (J1)–(J3) of `docs/reduction/SignerGiveUpCover2752.md`.

`rowsCover_of_tail`: `ReplayFacts` and `TailRows` give `RowsCover2752`. A stop at a replayed stage
cannot happen on the frame (`shared_fails_low`).
-/
set_option autoImplicit false

namespace Uniform2752.GiveUp
namespace Phys
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf)
open Uniform2752.SignRows (idx Stages)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
attribute [local irreducible] footprint seed message index stream

variable {D : Finset Query} {O Out : Type} (s : MachineState) (mark : Digest.Mark)
  (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
  (S : Salt → BitVec 256 → Stages O Out) (C : Set D) (R : ℕ → Digest.Place → Set D)
  (lost : OracleComp HashSpec Bool)

/-- The law side: the fresh-tail stops are covered by one visit sample. -/
def TailRows : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyPhys s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, selectPhys mark fs a = some p →
      ∃ v : FreshRetry.Visit (D → BitVec 256), ∀ (w : D → BitVec 256) (sa : Salt) (st : Stage),
        (S sa a).outcome (frameTape s n (lockedRun s C (footPhys C R) fs) x a w) p = Sum.inl st →
        (∀ i, Uniform2752.PhysSelect.stratum fs p = some i → idx st ≤ i) →
        v.fails w

variable {s mark visit S C R lost}

/-- **RowsCover2752 from the tail rows.** -/
theorem rowsCover_of_tail (rf : ReplayFacts s visit S C R) (tail : TailRows s mark visit S C R lost) :
    RowsCover2752 s mark visit lost C R := by
  intro n k fs x ready a p sel
  obtain ⟨v, cover⟩ := tail n k fs x ready a p sel
  refine ⟨v, fun w h => ?_⟩
  obtain ⟨p', st, sel', ev⟩ := frame_retry s mark visit h
  rw [sel] at sel'
  cases sel'
  rw [rf.compose, Stages.compose_eval] at ev
  exact cover w _ st ev fun i hi => shared_fails_low rf ready sel hi _ w ev

/-- The law side per stage: four rows, the `Visit` certificates, and for each stage a cover of its
fresh-tail stops on the frame by its own row (row `idx st`). -/
structure StageRows (n : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25))
    (a : BitVec 256) (p : Digest.Place) where
  visit : FreshRetry.Visit (D → BitVec 256)
  covers : ∀ (w : D → BitVec 256) (sa : Salt) (st : Stage),
    (S sa a).outcome (frameTape s n (lockedRun s C (footPhys C R) fs) x a w) p = Sum.inl st →
    (∀ i, Uniform2752.PhysSelect.stratum fs p = some i → idx st ≤ i) →
    (visit.row ⟨idx st, by cases st <;> decide⟩).fails w

theorem StageRows.tail {n : ℕ} {fs : History Digest.Place} {x : RetryPrefix.Env D (2^25)}
    {a : BitVec 256} {p : Digest.Place} (r : StageRows (s := s) (S := S) (C := C) (R := R) n fs x a p) :
    ∀ (w : D → BitVec 256) (sa : Salt) (st : Stage),
      (S sa a).outcome (frameTape s n (lockedRun s C (footPhys C R) fs) x a w) p = Sum.inl st →
      (∀ i, Uniform2752.PhysSelect.stratum fs p = some i → idx st ≤ i) → r.visit.fails w := by
  intro w sa st e t
  have h := r.covers w sa st e t
  unfold FreshRetry.Visit.fails
  cases st
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- `TailRows` from one `StageRows` per ready table and selected place. -/
theorem tail_of_stageRows
    (rows : ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
      ReadyPhys s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
        (n+1) (k+1) fs x →
      ∀ a p, selectPhys mark fs a = some p → StageRows (s := s) (S := S) (C := C) (R := R) n fs x a p) :
    TailRows s mark visit S C R lost :=
  fun n k fs x ready a p sel => ⟨_, (rows n k fs x ready a p sel).tail⟩

#print axioms rowsCover_of_tail
#print axioms tail_of_stageRows

end
end Phys
end Uniform2752.GiveUp
