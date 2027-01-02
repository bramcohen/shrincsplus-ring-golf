import SignLogHeapBudget2752
import SignLogHeadTrace2752

/-!
The run of one search, composed from its phase rules by a decreasing measure (cost plan H8).

`Phases l h` packages the phase rules of the paid traversal as hypotheses, one field per rule shape:
a type of logical configurations `C`, their realization on the machine `Real`, the terminal
configurations `Done` (the root offer, Miss, the Full exit), a well-founded order `lt` on `C`,
and a step counter `spent` carried in the configuration. The single field `rule` says that from a
realized configuration that is not terminal the installed image runs, with a stopped prefix and its
hash calls, to a realized configuration that is smaller, and that `spent` grows by at least the
number of steps taken.

* `Phases.run`: from any realized configuration the image reaches a realized terminal
  configuration, and the steps taken are at most the growth of `spent`. The proof is well-founded
  induction on `lt`. It needs no estimate on the time to a match.
* `lex3`, `lex3_wf`: the lexicographic order on a rank in `ℕ × ℕ × ℕ`, well-founded. The traversal
  instantiates `lt` by such a rank, see below.

Instantiation (the measure of `SignLogAtRequestTraversal2752.md`, "A decreasing measure", in flat
form). Take `rank c = (R, w, count − active)` with `R` the remaining half-steps of the internal
frames plus the free slots, `w` a weight of the phase (match and tip 0, row 1, seek 2, resume 3) and
`active` the index of the active frame. A descent keeps `R` and `w` and raises `active`. A tip, a
match and an advance lower `R`. Seek to row or tip, row to match, and resume to row lower `w` at the
same `R`. The waiting stack is part of `C`, so the start at First (already at a tip) needs no
separate induction. The terminal and `spent` fields are where `SignLogHeapBudget2752` attaches:
`spent` counts the ledger and `Done` carries the budget hypotheses.

The structure has no hypotheses beyond its fields. Any rule set given by H2-H7 instantiates it, and
the trivial system with `Done` true everywhere satisfies it, so the fields are jointly satisfiable.
-/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false

/-- The phase rules of one search, as hypotheses. -/
structure Phases (l : Layer) (h : Hash) where
  C : Type
  Real : C → MachineState → Prop
  Done : C → Prop
  lt : C → C → Prop
  wf : WellFounded lt
  spent : C → ℕ
  rule : ∀ c s, Real c s → ¬ Done c →
    ∃ c' t k qs, lt c' c ∧ Real c' t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k qs ∧
      k + spent c ≤ spent c'

/-- From a realized configuration the run reaches a realized terminal one. -/
theorem Phases.run {l : Layer} {h : Hash} (P : Phases l h) (c : P.C) :
    ∀ s, P.Real c s → ∃ c' t k qs, P.Done c' ∧ P.Real c' t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k qs ∧
      k + P.spent c ≤ P.spent c' := by
  induction c using P.wf.induction with
  | _ c ih =>
    intro s hs
    by_cases d : P.Done c
    · exact ⟨c,s,0,[],d,hs,Prefix.refl,TracePrefix.refl,by omega⟩
    · obtain ⟨c1,t1,k1,qs1,lt1,r1,p1,q1,sp1⟩ := P.rule c s hs d
      obtain ⟨c2,t2,k2,qs2,d2,r2,p2,q2,sp2⟩ := ih c1 lt1 t1 r1
      exact ⟨c2,t2,k1+k2,qs1++qs2,d2,r2,p1.trans p2,q1.trans q2,by omega⟩

/-- The lexicographic order on a rank in `ℕ × ℕ × ℕ`. -/
def lex3 {C : Type} (rank : C → ℕ × ℕ × ℕ) (a b : C) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (rank a) (rank b)

theorem lex3_wf {C : Type} (rank : C → ℕ × ℕ × ℕ) : WellFounded (lex3 rank) :=
  (invImage rank (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))).wf

theorem lex3_fst {C : Type} {rank : C → ℕ × ℕ × ℕ} {a b : C} (h : (rank a).1 < (rank b).1) :
    lex3 rank a b :=
  Prod.Lex.left _ _ h

theorem lex3_snd {C : Type} {rank : C → ℕ × ℕ × ℕ} {a b : C} (e : (rank a).1 = (rank b).1)
    (h : (rank a).2.1 < (rank b).2.1) : lex3 rank a b := by
  unfold lex3
  rw [Prod.lex_def]
  exact .inr ⟨e,Prod.Lex.left _ _ h⟩

theorem lex3_thd {C : Type} {rank : C → ℕ × ℕ × ℕ} {a b : C} (e : (rank a).1 = (rank b).1)
    (e2 : (rank a).2.1 = (rank b).2.1) (h : (rank a).2.2 < (rank b).2.2) : lex3 rank a b := by
  unfold lex3
  rw [Prod.lex_def]
  refine .inr ⟨e,?_⟩
  rw [Prod.lex_def]
  exact .inr ⟨e2,h⟩

end Alias29.U2752.LogHeap.Logical
