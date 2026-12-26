import Uniform2752MachineTransferGame

/-! # The common domain of §1

§1 of `docs/reduction/Uniform2754WorkerThreeMachine.md` asks for a common finite domain `D`
covering `InstallGame.domain pg player`, every coefficient request for every chosen seed and
the tests, and remarks that finite unions suffice. `commonDomain` is that union, and
`transfer_of_draws` is the transfer of `Uniform2752MachineTransferGame` with it in place, so
three more hypotheses are discharged:

* `ok`, that `D` covers `InstallGame.domain`;
* `sites`, that every coefficient request of the chosen seed lies in `D`;
* `covers`, the top-miss cover of `Plan.lost_bound` at every key.

Two things are left, and neither is arithmetic.

* `σ`, the 128-bit seed per key. §1 chooses one too and says to use the seed of the
  coefficient reads in an application, so which seed is actual is a fact about the
  submission's image, not something to prove here.
* `x` and `onMiss`, the HT3 draws and the implication from a missing tree result to
  `EmptyRoot`. §1 states these as premises of `Plan.lost_bound`. Discharging them means the
  top scan of the 2,752-byte keygen, which is in the held scan group, so it is out of scope
  for this session rather than open mathematics.

Nothing here bounds the observed mean, and nothing in §3 to §5 is in Lean.
-/

namespace Uniform2752.Machine
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.U2754.Images Alias29.U2752.Keygen
open Short2755.Windows (biasFactor)
open Short2755.Primary.RootGame.Alias29.External.InstallGame (wins domain)
open scoped ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option autoImplicit false

variable {A : Type} {sz : Sizes} (pg : Programs sz) (player : Adversary sz) (d : Plan A)
    (σ : SecretKey → BitVec 128)

/-- The common domain of §1: the footprint of the counted game, every coefficient request of
every chosen seed, and the footprint of the deletion test at every key. All three are finite,
so their union is a `Finset`, which is what §1 means by finite unions sufficing. -/
def commonDomain : Finset Query :=
  domain pg player ∪
      ((univ : Finset SecretKey).biUnion fun sk =>
        (univ : Finset Address).image (request (σ sk))) ∪
    (univ : Finset SecretKey).biUnion fun sk =>
      footprint (liftM (d.lost sk) : OracleComp World Bool)

/-- The `ok` premise: `D` covers the game's own footprint. -/
theorem domain_subset_commonDomain : domain pg player ⊆ commonDomain pg player d σ :=
  Finset.subset_union_left.trans Finset.subset_union_left

/-- The `sites` premise: every coefficient request of the chosen seed is a coordinate of `D`. -/
theorem request_mem_commonDomain (sk : SecretKey) (a : Address) :
    request (σ sk) a ∈ commonDomain pg player d σ :=
  mem_union_left _ (mem_union_right _
    (mem_biUnion.mpr ⟨sk, mem_univ sk, mem_image_of_mem _ (mem_univ a)⟩))

/-- The `covers` premise of `Plan.lost_bound`, at every key. -/
theorem lost_subset_commonDomain (sk : SecretKey) :
    footprint (liftM (d.lost sk) : OracleComp World Bool) ⊆ commonDomain pg player d σ :=
  fun _ hq => mem_union_right _ (mem_biUnion.mpr ⟨sk, mem_univ sk, hq⟩)

/-- Inequality (1) at the actual machine over the domain §1 builds. The only premises left
are the choice of seed and the HT3 draws. -/
theorem transfer_of_draws (s : Submission) (adv : Adversary s.sizes) (Q : ℕ)
    (x : SecretKey →
      ∀ j : Top.Site, Top.Draw (↥(commonDomain (machinePrograms s) adv d σ) → BitVec 256) j)
    (onMiss : ∀ sk g,
      evalWithAnswerFn (extend (commonDomain (machinePrograms s) adv d σ) ∅ g) (d.tree sk) = none →
        Top.EmptyRoot (x sk) g) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | s.securityExperiment adv] ≤
      717 / 2 ^ 142 + ENNReal.ofReal (biasFactor : ℝ) *
        expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
          (fun sk => Pr[wins Q | installedDraw
            (trialStep (machinePrograms s) adv d (σ sk)
              (commonDomain (machinePrograms s) adv d σ)
              (request_mem_commonDomain (machinePrograms s) adv d σ sk) sk)]) :=
  transfer_of_machine d s adv Q (commonDomain (machinePrograms s) adv d σ)
    (domain_subset_commonDomain (machinePrograms s) adv d σ) σ
    (request_mem_commonDomain (machinePrograms s) adv d σ)
    (lost_subset_commonDomain (machinePrograms s) adv d σ) x onMiss

/-- The same in the shape of the reduction's `top` hypothesis. -/
theorem top_of_draws (s : Submission) (adv : Adversary s.sizes) (Q : ℕ)
    (x : SecretKey →
      ∀ j : Top.Site, Top.Draw (↥(commonDomain (machinePrograms s) adv d σ) → BitVec 256) j)
    (onMiss : ∀ sk g,
      evalWithAnswerFn (extend (commonDomain (machinePrograms s) adv d σ) ∅ g) (d.tree sk) = none →
        Top.EmptyRoot (x sk) g) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | s.securityExperiment adv] ≤
      ENNReal.ofReal ((1 / 2 ^ 132 : ℚ) : ℝ) + ENNReal.ofReal (biasFactor : ℝ) *
        expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
          (fun sk => Pr[wins Q | installedDraw
            (trialStep (machinePrograms s) adv d (σ sk)
              (commonDomain (machinePrograms s) adv d σ)
              (request_mem_commonDomain (machinePrograms s) adv d σ sk) sk)]) :=
  (transfer_of_draws d σ s adv Q x onMiss).trans (add_le_add_left fixedLoss_le _)

#print axioms commonDomain
#print axioms transfer_of_draws
#print axioms top_of_draws
end
end Uniform2752.Machine
