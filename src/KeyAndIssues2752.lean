import HonestCostTransfer

/-! The deletion test for the installed reader. Charge loss once and apply
the message union bound on one table. No honest verification is needed. -/
namespace Uniform2752.Machine
open ShrincsGolf Alias29.Contest OracleComp OracleComp.EvalDist
open scoped Classical BigOperators
set_option autoImplicit false

def KeyAndIssues (s : Submission) (lost : SecretKey → OracleComp HashSpec Bool)
    (sk : SecretKey) (h : Hash) : Prop :=
  evalWithAnswerFn h (lost sk) = false ∧
    ∀ m : Message, (evalWithAnswerFn h (s.run .sign (sk, m))).output.isSome = true

/-- Joint experiment with one message. Both computations see the same oracle. -/
noncomputable def lossAndSign (s : Submission) (lost : SecretKey → OracleComp HashSpec Bool)
    (sk : SecretKey) (m : Message) :
    OracleComp HashSpec (Bool × RunResult (Output s.sizes .sign)) := do
  let l ← lost sk
  let r ← s.run .sign (sk, m)
  pure (l, r)

/-- The table may include additional queries for the player and the installation. -/
theorem notKeyAndIssues_mean (s : Submission) (lost : SecretKey → OracleComp HashSpec Bool)
    (sk : SecretKey) (D : Finset Query)
    (coverLost : footprint (liftM (lost sk) : OracleComp World Bool) ⊆ D)
    (covers : ∀ m, footprint (liftM (lossAndSign s lost sk m) : OracleComp World _) ⊆ D)
    (eK eT : ENNReal)
    (key : Pr[fun b => b = true | withRandomOracle (lost sk)] ≤ eK)
    (tail : ∀ m, Pr[fun p => p.1 = false ∧ p.2.output = none |
      withRandomOracle (lossAndSign s lost sk m)] ≤ eT)
    (budget : eK + (2 : ENNReal)^256 * eT ≤ FAILURE) :
    ENNReal.ofReal (𝔼 g, if ¬ KeyAndIssues s lost sk (extend D ∅ g) then (1 : ℝ) else 0) ≤
      FAILURE := by
  rw [← table_probability D (fun g => ¬ KeyAndIssues s lost sk (extend D ∅ g))]
  let fail : Option Message → (D → BitVec 256) → Prop
    | none, g => evalWithAnswerFn (extend D ∅ g) (lost sk) = true
    | some m, g => (evalWithAnswerFn (extend D ∅ g) (lossAndSign s lost sk m)).1 = false ∧
        (evalWithAnswerFn (extend D ∅ g) (lossAndSign s lost sk m)).2.output = none
  have union := probEvent_exists_finset_le_sum Finset.univ (tableDraw D) fail
  simp only [Finset.mem_univ, true_and] at union
  have transfer {α : Type} (p : OracleComp HashSpec α) (hp : footprint
      (liftM p : OracleComp World α) ⊆ D) (e : α → Prop) :
      Pr[fun g => e (evalWithAnswerFn (extend D ∅ g) p) | tableDraw D] =
        Pr[e | withRandomOracle p] := by
    rw [← probEvent_evalSPMF (withRandomOracle p), withRandomOracle_eager _ D hp,
      probEvent_evalSPMF, probEvent_map]
    rfl
  refine (probEvent_mono (fun g _ hg => ?_)).trans (union.trans ?_)
  · cases hl : evalWithAnswerFn (extend D ∅ g) (lost sk) with
    | true => exact ⟨none, hl⟩
    | false =>
      have hn : ¬ ∀ m : Message,
          (evalWithAnswerFn (extend D ∅ g) (s.run .sign (sk, m))).output.isSome = true :=
        fun ok => hg ⟨hl, ok⟩
      obtain ⟨m, hm⟩ := not_forall.mp hn
      cases hs : (evalWithAnswerFn (extend D ∅ g) (s.run .sign (sk, m))).output with
      | none =>
        refine ⟨some m, ?_, ?_⟩ <;>
          simp [lossAndSign, evalWithAnswerFn_bind, hl, hs]
      | some sig => exact False.elim (hm (by rw [hs]; rfl))
  rw [Fintype.sum_option]
  have h0 : Pr[fail none | tableDraw D] ≤ eK :=
    (transfer (lost sk) coverLost (fun b => b = true)).le.trans key
  refine (add_le_add h0 ?_).trans budget
  have bound (m : Message) : Pr[fail (some m) | tableDraw D] ≤ eT :=
    (transfer (lossAndSign s lost sk m) (covers m)
      (fun p => p.1 = false ∧ p.2.output = none)).le.trans (tail m)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun m _ => bound m)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show Fintype.card Message = 2 ^ 256 from Fintype.card_bitVec 256,
    Nat.cast_pow, Nat.cast_ofNat]

#print axioms notKeyAndIssues_mean
end Uniform2752.Machine
