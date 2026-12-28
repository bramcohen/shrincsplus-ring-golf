import SignRows2752
import Alias29Sim

/-!
Step 2 of `docs/reduction/SignerRowsCover2752.md` (generic): RC Lemma A and Lemma C for oracle
programs.

* `Within S h oa`: every query `oa` asks when run against `h` lies in `S` (the path depends on the
  answers, so this is stated at one table).
* `within_agree`: two tables that agree on `S` give the same run, and the run against the second
  also stays in `S`. This is Lemma A for one program. It is also Lemma C (replay): a stage whose
  program at `p` is its program at an earlier record `q` (address determinism (I4)), run against
  a table that agrees on `q`'s queried cells, returns `q`'s result.
* `paint L x ω`: the tape the attempt sees (locked cells from `x`, the rest from the redraw `ω`).
  `reads_of_within`: an outcome of a program whose queries stay in `R ∪ L` on every painted tape
  depends on the redraw only through `R`, in the `Reads` form that `Staged.Ordered` asks.
-/
set_option autoImplicit false

namespace Uniform2752.SignRows
open ShrincsGolf OracleComp OracleSpec

section
variable {α β : Type}

/-- Every query of `oa`, run against `h`, lies in `S`. -/
def Within (S : Set Query) (h : Hash) (oa : OracleComp HashSpec α) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ k => q ∈ S ∧ k (h q)) oa

theorem within_pure (S : Set Query) (h : Hash) (a : α) :
    Within S h (pure a : OracleComp HashSpec α) := trivial

/-- **Lemma A for one program**: tables agreeing on the cells the run queries give the same run. -/
theorem within_agree {S : Set Query} {h g : Hash} (e : ∀ q ∈ S, h q = g q)
    (oa : OracleComp HashSpec α) (w : Within S h oa) :
    evalWithAnswerFn h oa = evalWithAnswerFn g oa ∧ Within S g oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact ⟨rfl, trivial⟩
  | query_bind q k ih =>
    obtain ⟨hq, wk⟩ := (show q ∈ S ∧ Within S h (k (h q)) from w)
    have eq : h q = g q := e q hq
    obtain ⟨run, wg⟩ := ih (h q) wk
    rw [eq] at run wg
    refine ⟨?_, show q ∈ S ∧ Within S g (k (g q)) from ⟨hq, wg⟩⟩
    change evalWithAnswerFn h (k (h q)) = evalWithAnswerFn g (k (g q))
    rw [eq]
    exact run

theorem within_mono {S T : Set Query} (st : S ⊆ T) {h : Hash} (oa : OracleComp HashSpec α)
    (w : Within S h oa) : Within T h oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind q k ih =>
    obtain ⟨hq, wk⟩ := (show q ∈ S ∧ Within S h (k (h q)) from w)
    exact show q ∈ T ∧ Within T h (k (h q)) from ⟨st hq, ih _ wk⟩

/-- A bound computation stays in `S` when both parts do. -/
theorem within_bind {S : Set Query} {h : Hash} (oa : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) (w : Within S h oa)
    (wf : Within S h (f (evalWithAnswerFn h oa))) : Within S h (oa >>= f) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact wf
  | query_bind q k ih =>
    obtain ⟨hq, wk⟩ := (show q ∈ S ∧ Within S h (k (h q)) from w)
    refine show q ∈ S ∧ Within S h (k (h q) >>= f) from ⟨hq, ih _ wk ?_⟩
    exact wf
end

/-! ### Painted tapes -/

/-- The table an attempt sees: locked cells from `x`, the others from the redraw. -/
def paint (L : Set Query) [DecidablePred (· ∈ L)] (x ω : Query → BitVec 256) : Hash :=
  fun q => if q ∈ L then x q else ω q

/-- **An outcome of a localized program reads only its region.** If the program's queries stay in
`R ∪ L` on every painted tape, its result depends on the redraw only through `R`. -/
theorem reads_of_within {α X : Type} (L : Set Query) [DecidablePred (· ∈ L)]
    (x : Query → BitVec 256) (R : Set Query) (oa : OracleComp HashSpec α) (Φ : α → X)
    (w : ∀ ω, Within (R ∪ L) (paint L x ω) oa) :
    Reads R (fun ω => Φ (evalWithAnswerFn (paint L x ω) oa)) := by
  intro ω ω' agree
  have e : ∀ q ∈ R ∪ L, paint L x ω q = paint L x ω' q := by
    intro q hq
    unfold paint
    by_cases hl : q ∈ L
    · rw [if_pos hl, if_pos hl]
    · rw [if_neg hl, if_neg hl]
      rcases hq with hq | hq
      · exact agree q hq
      · exact absurd hq hl
  dsimp only
  rw [(within_agree e oa (w ω)).1]

/-- **Lemma C (replay)**: the run at `p` is the run at the earlier record `q` when the programs
agree (address determinism) and the table agrees on the cells `q`'s run queried. -/
theorem replay {α : Type} {S : Set Query} {hp hq : Hash} {op oq : OracleComp HashSpec α}
    (same : op = oq) (wq : Within S hq oq) (e : ∀ c ∈ S, hq c = hp c) :
    evalWithAnswerFn hp op = evalWithAnswerFn hq oq := by
  subst same
  exact (within_agree e op wq).1.symm

#print axioms within_agree
#print axioms within_bind
#print axioms reads_of_within
#print axioms replay

end Uniform2752.SignRows
