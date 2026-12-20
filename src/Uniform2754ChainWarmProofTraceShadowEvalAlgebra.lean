import Uniform2754ChainWarmProofTraceShadowWeightReadout

/-! Basic algebra of `evalK` (UNTESTED).
`evalK N p q s K = p^q * sum_{d<=N} K d * (q)_(s+d)` (ShadowRun) is used all over the shadow chain,
but only its pushed form (`eval_push`) and the order lemma `Below.eval` exist. Here: nonnegativity,
monotonicity in the coefficients, additivity, scaling, finite sums, cut-off invariance for
`q <= N <= M`, and `readK = evalK` (the weight-sum readout of ShadowWeightReadout is the same
function). Consumer: the inline sum manipulations in ShadowInflation (nonnegativity of the seeds),
ShadowReadout (linearity of the class output) and ShadowUpper (`Below.eval` is `evalK_mono` plus the
cut-off), which can now cite these lemmas instead of unfolding `evalK`. -/

namespace WarmCore.Intake.Shadow

theorem readK_eq_evalK (N : ℕ) (p : ℚ) (q s : ℕ) (K : ℕ → ℚ) :
    readK N p q s K = evalK N p q s K := rfl

theorem evalK_nonneg (N : ℕ) {p : ℚ} (q s : ℕ) {K : ℕ → ℚ} (hp : 0 ≤ p) (hK : ∀ d, 0 ≤ K d) :
    0 ≤ evalK N p q s K :=
  readK_nonneg N q s hp hK

theorem evalK_mono (N : ℕ) {p : ℚ} (q s : ℕ) {K K' : ℕ → ℚ} (hp : 0 ≤ p)
    (h : ∀ d, K d ≤ K' d) : evalK N p q s K ≤ evalK N p q s K' :=
  readK_mono N q s hp h

theorem evalK_add (N : ℕ) (p : ℚ) (q s : ℕ) (K K' : ℕ → ℚ) :
    evalK N p q s (fun d => K d + K' d) = evalK N p q s K + evalK N p q s K' :=
  readK_add N p q s K K'

theorem evalK_smul (N : ℕ) (p : ℚ) (q s : ℕ) (c : ℚ) (K : ℕ → ℚ) :
    evalK N p q s (fun d => c * K d) = c * evalK N p q s K :=
  readK_smul N p q s c K

theorem evalK_sum (N : ℕ) (p : ℚ) (q s : ℕ) {ι : Type*} (S : Finset ι) (K : ι → ℕ → ℚ) :
    evalK N p q s (fun d => ∑ i ∈ S, K i d) = ∑ i ∈ S, evalK N p q s (K i) :=
  readK_sum N p q s S K

theorem evalK_trunc {q N M : ℕ} (p : ℚ) (s : ℕ) (K : ℕ → ℚ) (hq : q ≤ N) (hNM : N ≤ M) :
    evalK M p q s K = evalK N p q s K :=
  readK_trunc p s K hq hNM

#print axioms evalK_nonneg
#print axioms evalK_mono
#print axioms evalK_add
#print axioms evalK_smul
#print axioms evalK_sum
#print axioms evalK_trunc

end WarmCore.Intake.Shadow
