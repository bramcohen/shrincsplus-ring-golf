import ReaderMeasurePoint2752

/-! R4.rep for the actual original key sampler. See ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.TagLaw
open ShrincsGolf Alias29.U2754.Images Alias29.Shortage
open Alias29.Contest (tableDraw tableSampler)
open Short2755.Primary.RootGame.Alias29.External
open Uniform2752.Reuse.Mask (avgKeys nu)
open Uniform2752.Machine (installedDraw layouts_nonempty)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option exponentiation.threshold 550
attribute [local irreducible] unpackCoefficients

variable (D : Finset Query)

theorem original_point (sk : SecretKey) (y : D → Ans) :
    Pr[= (sk,y) | Experiment.original D] =
      (Fintype.card SecretKey : ℝ≥0∞)⁻¹ * (Fintype.card (D → Ans) : ℝ≥0∞)⁻¹ := by
  change Pr[= (sk,y) | avgKeys ($ᵗ SecretKey : ProbComp SecretKey) (tableDraw D)] = _
  rw [product_point,probOutput_uniformSample,tableDraw,
    @probOutput_uniformSample _ (tableSampler D)]

theorem sampler_point (k : Key D) :
    Pr[= k | avgKeys nu (Experiment.original D)] = ENNReal.ofReal (atom D k : ℝ) := by
  rcases k with ⟨r,sk,y⟩
  rw [product_point,original_point,nu,installedDraw,redraw_point,← point_eq]
  have hl : 0 < (Root.layouts unpackCoefficients : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr layouts_nonempty
  have hf : 0 < (Root.fibre unpackCoefficients r : ℝ) := by
    have h : 0 < Root.fibre unpackCoefficients r :=
      Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    exact_mod_cast h
  have hs : 0 < (Fintype.card SecretKey : ℝ) := by exact_mod_cast Fintype.card_pos
  have hy : 0 < (Fintype.card (D → Ans) : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [Root.point,Root.prior,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_one]
  have inv (n : ℕ) (hn : 0 < (n : ℝ)) :
      (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (n : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hn,ENNReal.ofReal_one,ENNReal.ofReal_natCast,one_div]
  rw [inv _ hs,inv _ hy,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

variable (coin : Draw) (tree : RawTable × SecretKey → coin.I → Block (D → Ans))

theorem represents :
    (leaves D coin tree).Represents (avgKeys nu (Experiment.original D)) := by
  intro k
  rw [mass,sampler_point]

theorem prepared_direct (usable : Key D → Prop)
    (sel : (leaves D coin tree).LiveLeaf usable → Draw) :
    (tags D coin tree usable sel).Represents (avgKeys nu (Experiment.original D)) ∧
    (∀ k, (tags D coin tree usable sel).live k → usable k) ∧
    (∀ k, usable k → 0 < (tags D coin tree usable sel).mass k →
      (tags D coin tree usable sel).live k) :=
  ⟨represents D coin tree, Leaves.hu _ usable sel, Leaves.full _ usable sel⟩

#print axioms original_point
#print axioms sampler_point
#print axioms represents
#print axioms prepared_direct
end
end Uniform2752.Reader.Prep.TagLaw
