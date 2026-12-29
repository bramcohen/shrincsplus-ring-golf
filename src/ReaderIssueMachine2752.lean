import KeyAndIssues2752
import ReaderTestTransfer2752
import Uniform2754FinalGame21

/-! The security-only transfer in docs/reduction/ReaderIssueMachine2752.md. -/
namespace Uniform2752.Machine
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.U2754.Images Alias29.U2752.Keygen
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (probEvent_eq_ev_ind)
open Short2755.Windows (biasFactor)
open Short2755.Primary.RootGame.Alias29.External (chance_ok)
open Short2755.Primary.RootGame.Alias29.External.InstallGame (after wins withKey domain)
open scoped ENNReal Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option autoImplicit false

theorem transfer_of_machine_issues (s : Submission) (adv : Adversary s.sizes)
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
    (budget : eK + (2 : ENNReal)^256 * eT ≤ FAILURE) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | s.securityExperiment adv] ≤
      FAILURE + ENNReal.ofReal (biasFactor : ℝ) *
        expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
          (fun sk => Pr[wins Q | installedDraw
            (gatedStep (σ sk) D (sites sk) (false, 0)
              (fun g => KeyAndIssues s lost sk (extend D ∅ g))
              (fun g => runFixed (extend D ∅ g) (after (machinePrograms s) adv sk) 0))]) := by
  refine transfer_of_test_gated s adv D Q
    (fun sk g => withKey (machinePrograms s) adv Q sk (extend D ∅ g))
    σ sites (false, 0) (wins Q) (fun h => Bool.false_ne_true h.1)
    (fun sk g => runFixed (extend D ∅ g) (after (machinePrograms s) adv sk) 0)
    (Short2755.Primary.RootGame.Alias29.External.InstallGame.eager
      (machinePrograms s) adv Q D ok)
    (fun sk g => KeyAndIssues s lost sk (extend D ∅ g))
    (fun sk => notKeyAndIssues_mean s lost sk D (coverLost sk) (covers sk)
      eK eT (key sk) (tail sk) budget)
    (fun _ _ => (chance_ok _ _).2.1)
    (fun _ _ => (chance_ok _ _).1) ?_
  intro sk g
  rw [probEvent_eq_ev_ind, withKey]
  exact ((chance_ok _ _).2.2).symm

#print axioms transfer_of_machine_issues
end Uniform2752.Machine
