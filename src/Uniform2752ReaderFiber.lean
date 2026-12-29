import Uniform2752ReaderSelector
import Alias29ColumnDraws
import ShrincsGolfCandidate.Bgs4.Ext2899.EarlyFresh2899

/-! Rational atoms for the selector of ReaderPreparation2752 §2.
An option outside the range uses the original uniform word law. -/
namespace Uniform2752.Reader.Prep
open Short2755.Primary.RootGame.Alias29.External.Projection
open Short2755.Primary.RateAudit OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 Finset
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false

theorem fiber_atom {A B : Type} [Fintype A] [DecidableEq B] [SampleableType A]
    (f : A → B) (b : B) (a : A) :
    ∃ t : ℚ, 0 ≤ t ∧ Pr[= a | unifFiber f b] = ENNReal.ofReal (t : ℝ) := by
  by_cases ex : ∃ x, f x = b
  · by_cases h : f a = b
    · subst b
      let s := univ.filter fun x => f x = f a
      have hp : 0 < s.card := card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      refine ⟨(s.card : ℚ)⁻¹, by positivity, ?_⟩
      rw [probOutput_unifFiber_self, Rat.cast_inv, Rat.cast_natCast,
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hp), ENNReal.ofReal_natCast]
    · exact ⟨0, le_rfl, by rw [probOutput_unifFiber_ne f ex h]; simp⟩
  · haveI : Nonempty A := ⟨a⟩
    refine ⟨(Fintype.card A : ℚ)⁻¹, by positivity, ?_⟩
    unfold unifFiber
    rw [dif_neg ex, probOutput_uniformSample, Rat.cast_inv, Rat.cast_natCast,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]

theorem rational_law {A : Type} [Fintype A] (p : ProbComp A)
    (h : ∀ a, ∃ t : ℚ, 0 ≤ t ∧ Pr[= a | p] = ENNReal.ofReal (t : ℝ)) :
    ∃ l : Law A, ∀ a, Pr[= a | p] = ENNReal.ofReal (l.wt a : ℝ) := by
  choose t nn eq using h
  have one := ev_const p (1 : ℝ≥0∞)
  rw [expectedValue_def, tsum_fintype] at one
  simp only [mul_one, eq] at one
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => Rat.cast_nonneg.mpr (nn a)),
    ← Rat.cast_sum] at one
  have e := congrArg ENNReal.toReal one
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (sum_nonneg fun a _ => nn a)),
    ENNReal.toReal_one] at e
  exact ⟨⟨t, nn, by exact_mod_cast e⟩, eq⟩

end
end Uniform2752.Reader.Prep
