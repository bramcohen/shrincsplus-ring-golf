import ReaderSourcePrice2752
import ReaderPermuted2752
import MomentKeyMass

/-! ReaderTop2752 §2. The source projection may use its own placement
permutation. Usability must factor through the exterior index for the
ReaderPath sum. It need not be constant on a source table fibre. -/
namespace Uniform2752.Machine
open Finset ShrincsGolf OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.CodeW (umean umean_prod_fst umean_congr)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures Laws usable usableMass eps)
open Short2755.Primary.RootGame.Alias29.External.Projection (sameEV)
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K Ω : Type} [Fintype Ω] [Nonempty Ω] {p : ProbComp K}
    (r : Replica p) (e : ReaderPopulation Ω ≃ r.I)

theorem reindexed_source_price [Fintype K] [DecidableEq K]
    (charge : ReaderPopulation Ω → ℚ) (amount : K → ENNReal)
    (nn : ∀ i, 0 ≤ charge i)
    (price : ∀ k, (∑ i ∈ univ.filter (fun i => r.out (e i) = k),
        ENNReal.ofReal (charge i : ℝ)) ≤
      ((univ.filter (fun i => r.out (e i) = k)).card : ENNReal) * amount k) :
    ENNReal.ofReal (((∑ ω, ∑ a, ∑ b, charge (ω, a, b)) /
      ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) : ℚ) : ℝ) ≤ expectedValue p amount := by
  rw [sameEV (r.reindex e).law, expectedValue_map]
  simpa only [Replica.reindex, ReaderPopulation, umean, Fintype.sum_prod_type, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    uniform_charge_le (fun i => r.out (e i)) charge amount nn price

/-- Expose the exact counting identity of installedPath2752 together
with the upper bound needed to absorb the residual. -/
theorem reader_unusable_mass (bad : K → Failures) (law : Laws p bad)
    (Us : Ω → Prop) (factor : ∀ z, usable (bad (r.out (e z))) ↔ Us z.1) :
    ∃ ε : ℚ, 0 ≤ ε ∧ ε ≤ 1/2^160 ∧
      (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω := by
  let ε := (Fintype.card {ω // ¬ Us ω} : ℚ) / Fintype.card Ω
  refine ⟨ε, by unfold ε; positivity, ?_, (div_mul_cancel₀ _
    (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card Ω : ℚ) ≠ 0)).symm⟩
  let f (k : K) : ℚ := if ¬ usable (bad k) then 1 else 0
  have nn : ∀ k, 0 ≤ f k := by intro k; unfold f; split <;> simp
  have avg : umean (ReaderPopulation Ω) (fun z => f (r.out (e z))) = ε := by
    trans umean (ReaderPopulation Ω) (fun z => if ¬ Us z.1 then (1 : ℚ) else 0)
    · exact umean_congr fun z => by simp only [f, factor z]
    rw [umean_prod_fst (B := Fin (2^128) × Fin (2^128)) (fun ω => if ¬ Us ω then 1 else 0)]
    unfold umean ε
    rw [Fintype.card_subtype, card_filter]
    push_cast
    simp
  have prob : Pr[fun k => ¬ usable (bad k) | p] = ENNReal.ofReal (ε : ℝ) := by
    rw [← expectedValue_ite_one, ← avg]
    refine Eq.trans ?_ ((r.reindex e).mean f nn)
    apply congrArg (expectedValue p)
    funext k
    unfold f
    split <;> simp
  have h := usableMass p bad law
  rw [prob, eps] at h
  exact (Rat.cast_le (K := ℝ)).mp
    ((ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr (by positivity))).mp h)

#print axioms reindexed_source_price
#print axioms reader_unusable_mass
end
end Uniform2752.Machine
