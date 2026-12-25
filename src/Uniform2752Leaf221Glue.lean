import ShrincsGolf.Statements
import Assembly2752

/-! Built in isolation before landing. Leaf 2.2.1, the Lean-only parts, for the 2,752 candidate.

Two pieces, over explicit hypotheses for everything that belongs to the math owner:
1. `security_of_leaf`: wrapper from the pooled-pair game bound to `Submission.Security`
   (cases Q < 3 key floor, 3 <= Q <= 2^127 + 2 game bound, Q > 2^127 + 2 trivial).
2. `certificate_2752_of_leaf`: the honest-side glue, `Alias29.U2752.certificate_of_paths` with its
   `security` input supplied by (1).

Hypotheses (not proved here):
- `link` (Lean, TOP_OF_CHAIN 7/8): the security experiment's win event is dominated by the
  branch game, `Pr[won and calls <= Q | securityExperiment adversary] <= winProb adversary Q`,
  where `winProb adversary Q` is `Pr[InstallGame.wins Q | experiment (candidateRun z) opponent]`.
- `leaf` (math owner): `securityLeafPooled`/`fundedResampledPooled21` at the 2,752 service. It needs
  `screened : ClosedHigh.Screened lo hi` (ordinary + deep/high tables, excluded tables), `okRun`
  (`LocalMatches z k` for every run key), `receipts` (`Fresh.Kept.Evidence`) and `exec`.
- `floor` (math owner, key floor): for Q < 3 the win probability is at most Q / 2^127.
- Honest side: `k`, `m`, `a` of `certificate_of_paths` (`KeyEvidence`, `MachineEvidence`,
  `AverageEvidence`; the latter from SignRetryEvidence2752.averageOfRuns). -/

namespace Uniform2752.Leaf221Glue
open ShrincsGolf OracleComp OracleComp.EvalDist
set_option autoImplicit false

/-- The pooled price pair of 2.2.1: `Screened` is `ClosedHigh.Screened` (abstract here), with the two
numeric caps of `securityLeafPooled`. -/
structure PooledPair (Screened : ℚ → ℚ → Prop) (lo hi : ℚ) : Prop where
  screened : Screened lo hi
  high : hi ≤ 273258277 / 10 ^ 5
  pool : lo + hi ≤ 62378397285 / 10 ^ 7

/-- The batched targets (lo + hi = 5,990.416813) fit under the pool cap. -/
theorem batched_pool : (5990416813 / 10 ^ 6 : ℚ) ≤ 62378397285 / 10 ^ 7 := by norm_num

/-- `ofReal (Q * (1 / 2^127)) = Q / 2^127` in `ENNReal`. -/
theorem ofReal_quot (Q : Nat) :
    ENNReal.ofReal ((Q : ℝ) * (1 / 2 ^ 127)) = (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  have h : (0 : ℝ) < 2 ^ 127 := by positivity
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg Q), ENNReal.ofReal_natCast, one_div,
    ENNReal.ofReal_inv_of_pos h, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
    div_eq_mul_inv]
  rfl

/-- Wrapper: pooled-pair game bound to `Submission.Security`. -/
theorem security_of_leaf (submission : Submission)
    (winProb : Adversary submission.sizes → Nat → ENNReal)
    (link : ∀ (adversary : Adversary submission.sizes) (Q : Nat), 1 ≤ Q →
      Pr[fun (won, calls) => won = true ∧ calls ≤ Q | submission.securityExperiment adversary]
        ≤ winProb adversary Q)
    (leaf : ∀ (adversary : Adversary submission.sizes) (Q : Nat), 3 ≤ Q → Q - 2 ≤ 2 ^ 127 →
      winProb adversary Q ≤ ENNReal.ofReal ((Q : ℝ) * (1 / 2 ^ 127)))
    (floor : ∀ (adversary : Adversary submission.sizes) (Q : Nat), 1 ≤ Q → Q < 3 →
      Pr[fun (won, calls) => won = true ∧ calls ≤ Q | submission.securityExperiment adversary]
        ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS) :
    submission.Security := by
  intro adversary Q hQ
  by_cases small : Q < 3
  · exact floor adversary Q hQ small
  · by_cases big : Q - 2 ≤ 2 ^ 127
    · exact (link adversary Q hQ).trans
        ((leaf adversary Q (not_lt.mp small) big).trans (ofReal_quot Q).le)
    · refine probEvent_le_one.trans ?_
      have hb : 2 ^ SECURITY_BITS ≤ Q := by
        have : 2 ^ 127 < Q - 2 := not_le.mp big
        simp only [SECURITY_BITS]
        omega
      rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul]
      exact_mod_cast hb

/-- 2,752 certificate: honest-side evidence of `certificate_of_paths`, security from the leaf. -/
theorem certificate_2752_of_leaf {A Salt Body : Type} {ordinary : ℕ} {kg sg vf : ShrincsGolf.Riscv.Image}
    (ks : kg.byteSize < MAX_PROGRAM_BYTES) (ss : sg.byteSize < MAX_PROGRAM_BYTES)
    (vs : vf.byteSize < MAX_PROGRAM_BYTES)
    (k : Alias29.U2752.KeyEvidence (Alias29.U2752.submission kg sg vf) A)
    (m : Alias29.U2752.MachineEvidence (Alias29.U2752.submission kg sg vf) Salt Body ordinary)
    (a : Alias29.U2752.AverageEvidence (Alias29.U2752.submission kg sg vf))
    (winProb : Adversary (Alias29.U2752.submission kg sg vf).sizes → Nat → ENNReal)
    (link : ∀ (adversary : Adversary (Alias29.U2752.submission kg sg vf).sizes) (Q : Nat), 1 ≤ Q →
      Pr[fun (won, calls) => won = true ∧ calls ≤ Q |
        (Alias29.U2752.submission kg sg vf).securityExperiment adversary] ≤ winProb adversary Q)
    (leaf : ∀ (adversary : Adversary (Alias29.U2752.submission kg sg vf).sizes) (Q : Nat),
      3 ≤ Q → Q - 2 ≤ 2 ^ 127 →
      winProb adversary Q ≤ ENNReal.ofReal ((Q : ℝ) * (1 / 2 ^ 127)))
    (floor : ∀ (adversary : Adversary (Alias29.U2752.submission kg sg vf).sizes) (Q : Nat),
      1 ≤ Q → Q < 3 →
      Pr[fun (won, calls) => won = true ∧ calls ≤ Q |
        (Alias29.U2752.submission kg sg vf).securityExperiment adversary]
        ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS) :
    Certificate (Alias29.U2752.submission kg sg vf) (ordinary + 293410) :=
  Alias29.U2752.certificate_of_paths ks ss vs k m a
    (security_of_leaf (Alias29.U2752.submission kg sg vf) winProb link leaf floor)

#print axioms security_of_leaf
#print axioms certificate_2752_of_leaf
end Uniform2752.Leaf221Glue
