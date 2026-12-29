import ReaderSourceLaw2752

/-! ReaderTop2752 §2, source payment. Sum over all copies of each
key before comparing with the quoted amount. Empty fibres cost zero. -/
namespace Uniform2752.Machine
open Finset ShrincsGolf OracleComp OracleComp.EvalDist
open Alias29.U2754.Images
open ShrincsGolfCandidate.CodeW (umean)
open Short2755.Primary.RootGame.Alias29.External.Experiment (Seed original)
open Short2755.Primary.RootGame.Counter92 (uniform uniformMean)
open Uniform2752.Reuse.Mask (avgKeys nu)
open scoped Classical ENNReal BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 400000

theorem uniform_charge_le {I K : Type} [Fintype I] [Nonempty I] [Fintype K] [DecidableEq K]
    (key : I → K) (charge : I → ℚ) (amount : K → ENNReal)
    (nn : ∀ i, 0 ≤ charge i)
    (price : ∀ k, (∑ i ∈ univ.filter (fun i => key i = k),
        ENNReal.ofReal (charge i : ℝ)) ≤
      ((univ.filter (fun i => key i = k)).card : ENNReal) * amount k) :
    ENNReal.ofReal (umean I charge : ℝ) ≤
      expectedValue (uniform I) (fun i => amount (key i)) := by
  rw [← uniformMean charge nn]
  simp only [expectedValue_def, tsum_fintype, uniform,
    @probOutput_uniformSample I (SampleableType.ofFintype I), ← Finset.mul_sum]
  refine mul_le_mul' le_rfl ?_
  conv_lhs => rw [← sum_fiberwise (s := univ) (g := key)]
  conv_rhs => rw [← sum_fiberwise (s := univ) (g := key)]
  refine sum_le_sum fun k _ => (price k).trans_eq ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun i hi => congrArg amount (mem_filter.mp hi).2.symm

/-- A single inequality per key suffices. The charge may vary among
copies of that key and the amount may be infinite. -/
theorem readerSource_price (s : Submission) (adv : Adversary s.sizes) (D : Finset Query)
    (r : Replica (readerBaseDraw s adv D))
    (charge : ReaderPopulation r.I → ℚ) (amount : RawTable × Seed D → ENNReal)
    (nn : ∀ i, 0 ≤ charge i)
    (price : ∀ k, (∑ i ∈ univ.filter (fun i => readerSource s adv D r i = k),
        ENNReal.ofReal (charge i : ℝ)) ≤
      ((univ.filter (fun i => readerSource s adv D r i = k)).card : ENNReal) * amount k) :
    ENNReal.ofReal (((∑ ω, ∑ a, ∑ b, charge (ω, a, b)) /
      ((Fintype.card r.I : ℚ) * (2^128 * 2^128)) : ℚ) : ℝ) ≤
        expectedValue (avgKeys nu (original D)) amount := by
  rw [readerSource_amount s adv D r]
  simpa only [ReaderPopulation, umean, Fintype.sum_prod_type, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    uniform_charge_le (readerSource s adv D r) charge amount nn price

#print axioms uniform_charge_le
#print axioms readerSource_price
end
end Uniform2752.Machine
