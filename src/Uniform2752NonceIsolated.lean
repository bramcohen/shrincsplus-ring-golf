import Uniform2752NonceCellRow
import Uniform2752AskedFootprint

/-! Concrete isolated evaluation over two completions. See NonceRun2752.md. -/
namespace Uniform2752.Reader.PM
open ShrincsGolf OracleComp Alias29.U2754.Images
open Alias29.Contest (extend)
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.KeyTreeSep (QAll footprint_of_qall)
open Uniform2752.Asked (eval_on_calls calls_subset_footprint)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
attribute [local irreducible] Bank.book

structure Fibre {D : Finset Query} (B : Type) (p : P) (old newTable : Tab D) where
  hb : Bank.book ⊆ D
  deep : B → Tab D → Zeros p
  b : B
  c : B
  same : retain (quarter_book hb) p deep b old =
    retain (quarter_book hb) p deep c newTable

variable {D : Finset Query} {B α : Type} {p : P} {old newTable : Tab D}
    (r : Fibre B p old newTable) {x : OracleComp HashSpec α}

def isolatedRun (r : Fibre B p old newTable) (ok : QAll (Away p) x) :
    RecordRun D B (Option α) p where
  hb := r.hb
  deep := r.deep
  b := r.b
  c := r.c
  old := old
  newTable := newTable
  same := r.same
  advance := fun f _ => some (evalWithAnswerFn (extend D ∅ f) x)
  reads := fun _ q => Away p q.val
  locality := by
    intro f g _ eq
    apply congrArg some
    apply eval_on_calls
    intro q hq
    have away := footprint_of_qall _ x ok q (calls_subset_footprint _ x q hq)
    by_cases mem : q ∈ D
    · simp only [extend,dif_pos mem,eq ⟨q,mem⟩ away]
    · simp only [extend,dif_neg mem]
  left := fun i => if i = 0 then none else some (evalWithAnswerFn (extend D ∅ old) x)
  right := fun i => if i = 0 then none else some (evalWithAnswerFn (extend D ∅ newTable) x)
  len := 1
  init := rfl
  oldStep := fun _ _ => rfl
  newStep := fun _ _ => rfl
  misses := by
    rintro _ _ q away ⟨j,rfl⟩
    exact away (packetRow p (r.deep r.b (mask old)) j)

include r in
theorem Fibre.isolated (ok : QAll (Away p) x) :
    evalWithAnswerFn (extend D ∅ old) x = evalWithAnswerFn (extend D ∅ newTable) x :=
  Option.some.inj ((isolatedRun r ok).agree 1 le_rfl)

def isolatedTests (r : Fibre B p old newTable) (ok : QAll (Away p) x)
    (test : ℕ → α → Prop) : RecordTests p where
  D := D
  B := B
  S := Option α
  run := isolatedRun r ok
  test := fun i y => ∃ a, y = some a ∧ test i a

#print axioms Fibre.isolated
end
end Uniform2752.Reader.PM
