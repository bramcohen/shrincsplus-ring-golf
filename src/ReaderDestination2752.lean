import ReaderIssueTape2752

/-! Destination comparison of ReaderTop2752 §2 in the sum convention
of ReaderPath2752. The required equality concerns the whole sample. -/
namespace Uniform2752.Machine
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.U2754.Images
open ShrincsGolfCandidate.CodeW (umean)
open Short2755.Windows (biasFactor)
open Short2755.Primary.RootGame.Alias29.External.InstallGame (domain)
open Short2755.Primary.RootGame.Counter92 (uniform uniformMean)
open scoped ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option autoImplicit false

abbrev ReaderPopulation (Ω : Type) := Ω × Fin (2^128) × Fin (2^128)

/-- The indicator is definitionally the rational indicator of ReaderPath. -/
def readerIndicator {Ω : Type} {D : Finset Query}
    (s : Submission) (adv : Adversary s.sizes) (Q : ℕ)
    (lost : SecretKey → OracleComp HashSpec Bool)
    (dst : ReaderPopulation Ω → ReaderSample D)
    (ω : Ω) (a b : Fin (2^128)) : ℚ :=
  if readerWin s adv Q D lost (dst (ω, a, b)) then 1 else 0

theorem readerIndicator_le_one {Ω : Type} {D : Finset Query}
    (s : Submission) (adv : Adversary s.sizes) (Q : ℕ)
    (lost : SecretKey → OracleComp HashSpec Bool)
    (dst : ReaderPopulation Ω → ReaderSample D)
    (ω : Ω) (a b : Fin (2^128)) :
    readerIndicator s adv Q lost dst ω a b ≤ 1 := by
  unfold readerIndicator
  split <;> simp

private theorem uniform_event {A : Type} [Fintype A] [Nonempty A] (E : A → Prop) :
    Pr[E | uniform A] = ENNReal.ofReal ((umean A (fun z => if E z then 1 else 0) : ℚ) : ℝ) := by
  rw [← expectedValue_ite_one, ← uniformMean (fun z => if E z then 1 else 0) (by intro z; split <;> norm_num)]
  apply congrArg (expectedValue (uniform A))
  funext z
  split <;> simp

/-- The uniform population may contain replicated copies. Its destination
projection must have the installed law including the player tape. -/
theorem installedWin2752 (s : Submission) (adv : Adversary s.sizes)
    (Q : ℕ) (D : Finset Query)
    (ok : domain (machinePrograms s) adv ⊆ D)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)
    (lost : SecretKey → OracleComp HashSpec Bool)
    (coverLost : ∀ sk, footprint (liftM (lost sk) : OracleComp World Bool) ⊆ D)
    (covers : ∀ sk m, footprint (liftM (lossAndSign s lost sk m) : OracleComp World _) ⊆ D)
    (eK eT : ENNReal)
    (key : ∀ sk, Pr[fun b => b = true | withRandomOracle (lost sk)] ≤ eK)
    (tail : ∀ sk m, Pr[fun p => p.1 = false ∧ p.2.output = none |
      withRandomOracle (lossAndSign s lost sk m)] ≤ eT)
    (budget : eK + (2 : ENNReal)^256 * eT ≤ FAILURE)
    {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (dst : ReaderPopulation Ω → ReaderSample D)
    (law : 𝒮[readerDraw s adv D σ sites] = 𝒮[dst <$> uniform (ReaderPopulation Ω)]) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | s.securityExperiment adv] ≤
      FAILURE + ENNReal.ofReal (biasFactor : ℝ) *
        ENNReal.ofReal (((∑ ω, ∑ a, ∑ b, readerIndicator s adv Q lost dst ω a b) /
          ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) : ℚ) : ℝ) := by
  have h := transfer_of_machine_issues s adv Q D ok σ sites lost coverLost covers
    eK eT key tail budget
  rw [readerWin_mean, ← probEvent_evalSPMF (readerDraw s adv D σ sites), law,
    probEvent_evalSPMF, probEvent_map, uniform_event] at h
  simpa only [ReaderPopulation, umean, Fintype.sum_prod_type, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Function.comp_apply, readerIndicator] using h

#print axioms readerIndicator_le_one
#print axioms installedWin2752
end
end Uniform2752.Machine
