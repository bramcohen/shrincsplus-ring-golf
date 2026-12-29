import ReaderUsable2752
import Uniform2752ReaderPreparation

/-! ReaderCompletion2752. Identify the count with the specified leaf
mass, so the path and source use the same rational loss. -/
namespace Uniform2752.Machine
open Finset ShrincsGolf OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.CodeW (umean umean_prod_fst umean_congr)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open Uniform2752.Reader.Prep (Tags)
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K Ω : Type} [Fintype Ω] [Nonempty Ω] {p : ProbComp K}
    (r : Replica p) (e : ReaderPopulation Ω ≃ r.I)

theorem reader_exact_count (bad : K → Failures) (Us : Ω → Prop)
    (factor : ∀ z, usable (bad (r.out (e z))) ↔ Us z.1)
    (ε : ℚ) (hn : 0 ≤ ε)
    (h : Pr[fun k => ¬ usable (bad k) | p] = ENNReal.ofReal (ε : ℝ)) :
    (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω := by
  let δ := (Fintype.card {ω // ¬ Us ω} : ℚ) / Fintype.card Ω
  let f (k : K) : ℚ := if ¬ usable (bad k) then 1 else 0
  have nn : ∀ k, 0 ≤ f k := by intro k; unfold f; split <;> simp
  have avg : umean (ReaderPopulation Ω) (fun z => f (r.out (e z))) = δ := by
    trans umean (ReaderPopulation Ω) (fun z => if ¬ Us z.1 then (1 : ℚ) else 0)
    · exact umean_congr fun z => by simp only [f, factor z]
    rw [umean_prod_fst (B := Fin (2^128) × Fin (2^128)) (fun ω => if ¬ Us ω then 1 else 0)]
    unfold umean δ
    rw [Fintype.card_subtype, card_filter]
    push_cast
    simp
  have prob : Pr[fun k => ¬ usable (bad k) | p] = ENNReal.ofReal (δ : ℝ) := by
    rw [← expectedValue_ite_one, ← avg]
    refine Eq.trans ?_ ((r.reindex e).mean f nn)
    apply congrArg (expectedValue p)
    funext k
    unfold f
    split <;> simp
  have hδε : δ = ε := by
    suffices he : (δ : ℝ) = (ε : ℝ) by exact_mod_cast he
    exact (ENNReal.ofReal_eq_ofReal_iff (Rat.cast_nonneg.mpr (by unfold δ; positivity))
      (Rat.cast_nonneg.mpr hn)).mp (prob.symm.trans h)
  rw [← hδε]
  exact (div_mul_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero :
    (Fintype.card Ω : ℚ) ≠ 0)).symm
#print axioms reader_exact_count

theorem reader_leaf_count {Z : Type} [Fintype Z] [DecidableEq K]
    (bad : K → Failures) (Us : Ω → Prop)
    (factor : ∀ z, usable (bad (r.out (e z))) ↔ Us z.1)
    (T : Tags K Z) (rep : T.Represents p) :
    (Fintype.card {ω // ¬ Us ω} : ℚ) =
      (∑ z ∈ univ.filter (fun z => ¬ usable (bad (T.key z))), T.p z) * Fintype.card Ω := by
  refine reader_exact_count r e bad Us factor _ (sum_nonneg fun z _ => T.p_nn z) ?_
  rw [← expectedValue_ite_one, T.toLeaves.ev_eq rep, Rat.cast_sum,
    ENNReal.ofReal_sum_of_nonneg (fun z _ => Rat.cast_nonneg.mpr (T.p_nn z)), sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : usable (bad (T.key z)) <;> simp [h]

#print axioms reader_leaf_count
end
end Uniform2752.Machine
