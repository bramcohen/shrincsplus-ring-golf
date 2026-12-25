import HonestRetryQueries

/-! Section 3.2. A cost model can be built on just the queries that it needs.
Adding the key event or a complete stream of salts to that table afterwards
does not change the charge on any run or its average price. -/

namespace Alias29.Contest
open OracleComp ShrincsGolf
open scoped BigOperators Classical
noncomputable section
attribute [local irreducible] footprint

variable {α : Type} {h k : Hash}

private theorem fixed_on_footprint (p : OracleComp World α)
    (agree : ∀ q ∈ footprint p, h q = k q) :
    simulateQ (fixed h) p = simulateQ (fixed k) p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
    cases q with
    | inl u =>
      apply congrArg (fun f => (fixed h (.inl u)) >>= f)
      funext v
      exact ih v fun q hq => agree q ((mem_footprint_query_inl u next q).mpr ⟨v, hq⟩)
    | inr q =>
      have eq := agree q ((mem_footprint_query_inr q next q).mpr (Or.inl rfl))
      simp only [fixed, eq, pure_bind]
      exact ih (k q) fun r hr => agree r
        ((mem_footprint_query_inr q next r).mpr (Or.inr ⟨k q, hr⟩))

theorem eval_on_footprint (p : OracleComp HashSpec α)
    (agree : ∀ q ∈ footprint (liftM p : OracleComp World α), h q = k q) :
    evalWithAnswerFn h p = evalWithAnswerFn k p := by
  have a := fixed_on_footprint (liftM p : OracleComp World α) agree
  simpa only [fixed_liftM, pure_inj] using a

/-- Average over unused answers first. -/
theorem restriction_average {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (i : X ↪ Y)
    (f : (X → BitVec 256) → ℝ) :
    (𝔼 g : Y → BitVec 256, f (fun x => g (i x))) = 𝔼 v, f v := by
  refine (Fintype.expect_equiv (splitQueries i) (fun g => f (fun x => g (i x)))
    (fun p => f p.2) (fun _ => rfl)).trans ?_
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp

namespace CostBound

variable {p : OracleComp HashSpec (RunResult α)} {budget : Nat}

def enlarge (model : CostBound p budget) (D : Finset Query) (sub : model.queries ⊆ D) :
    CostBound p budget where
  queries := D
  covers := model.covers.trans sub
  count g := model.count (fun q => g ⟨q.val, sub q.property⟩)
  dominates g := by
    refine le_trans (le_of_eq ?_) (model.dominates (fun q => g ⟨q.val, sub q.property⟩))
    apply congrArg RunResult.compressions
    apply eval_on_footprint p
    intro q hq
    have h₁ := model.covers hq
    have h₂ := sub h₁
    simp only [extend, dif_pos h₁, dif_pos h₂]
  moment := by
    let i : model.queries ↪ D := ⟨fun q => ⟨q.val, sub q.property⟩,
      fun _ _ e => Subtype.ext (congrArg (fun q : D => q.val) e)⟩
    have h := restriction_average i (fun g => blockRate budget ^ model.count g)
    exact h.trans_le model.moment

end CostBound

#print axioms eval_on_footprint
#print axioms restriction_average
#print axioms CostBound.enlarge
end
end Alias29.Contest
