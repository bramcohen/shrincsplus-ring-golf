import ReaderIssueMachine2752
import Alias29ColumnDice

/-! ReaderTop2752 §1. One tape bound for all secrets. Keep the secret,
raw packet table, installed assignment and player tape together. -/
namespace Uniform2752.Machine
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.U2754.Images
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind ind_of_not probEvent_eq_ev_ind)
open Short2755.Primary.RootGame.Alias29.External.InstallGame (after wins)
open Short2755.Primary.RootGame.Alias29.External.Projection
  (Coins TS coinBound execute withCoins sameEV)
open Short2755.Primary.RootGame.Counter92 (uniform redraw)
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option autoImplicit false

variable (s : Submission) (adv : Adversary s.sizes)

def readerCoinBound : ℕ :=
  univ.sup fun sk => coinBound (count (after (machinePrograms s) adv sk) 0)

abbrev ReaderSample (D : Finset Query) :=
  SecretKey × RawTable × (↥D → BitVec 256) × Coins

def readerDraw (D : Finset Query) (σ : SecretKey → BitVec 128)
    (sites : ∀ sk a, request (σ sk) a ∈ D) : ProbComp (ReaderSample D) :=
  ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
    installedDraw fun r =>
      uniform (↥D → BitVec 256) >>= fun z =>
        TS (readerCoinBound s adv) >>= fun tp =>
          pure (sk, r, install (σ sk) D (sites sk) r z, tp)

def keptWin (Q : ℕ) (lost : SecretKey → OracleComp HashSpec Bool)
    (sk : SecretKey) (h : Hash) (tp : Coins) : Prop :=
  KeyAndIssues s lost sk h ∧
    wins Q (execute h tp (count (after (machinePrograms s) adv sk) 0) 0)

def readerWin (Q : ℕ) (D : Finset Query) (lost : SecretKey → OracleComp HashSpec Bool)
    (d : ReaderSample D) : Prop :=
  keptWin s adv Q lost d.1 (extend D ∅ d.2.2.1) d.2.2.2

theorem keptWin_mean (Q : ℕ) (lost : SecretKey → OracleComp HashSpec Bool)
    (sk : SecretKey) (h : Hash) :
    expectedValue (if KeyAndIssues s lost sk h then
        runFixed h (after (machinePrograms s) adv sk) 0 else pure (false, 0))
      (fun x => ind (wins Q x)) =
    expectedValue (TS (readerCoinBound s adv)) (fun tp => ind (keptWin s adv Q lost sk h tp)) := by
  by_cases ok : KeyAndIssues s lost sk h
  · have bound : 0 + coinBound (count (after (machinePrograms s) adv sk) 0) ≤
        readerCoinBound s adv := by
      rw [zero_add]
      exact le_sup (f := fun k => coinBound (count (after (machinePrograms s) adv k) 0))
        (mem_univ sk)
    rw [if_pos ok, sameEV (withCoins h _ _ 0 bound), expectedValue_bind]
    simp only [expectedValue_pure, keptWin, ok, true_and]
  · rw [if_neg ok, expectedValue_pure,
      ind_of_not (show ¬ wins Q ((false, 0) : Bool × ℕ) from fun h => Bool.false_ne_true h.1)]
    simp only [keptWin, ok, false_and, ind_of_not (not_false : ¬ False)]
    rw [expectedValue_const (by simp)]

/-- Joint destination law. The tape is drawn even when the test rejects. -/
theorem readerWin_mean (Q : ℕ) (D : Finset Query)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)
    (lost : SecretKey → OracleComp HashSpec Bool) :
    expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
      (fun sk => Pr[wins Q | installedDraw
        (gatedStep (σ sk) D (sites sk) (false, 0)
          (fun g => KeyAndIssues s lost sk (extend D ∅ g))
          (fun g => runFixed (extend D ∅ g) (after (machinePrograms s) adv sk) 0))]) =
      Pr[readerWin s adv Q D lost | readerDraw s adv D σ sites] := by
  simp only [readerDraw, installedDraw, redraw, gatedStep, probEvent_eq_ev_ind,
    expectedValue_bind, expectedValue_pure, readerWin, keptWin_mean]

#print axioms keptWin_mean
#print axioms readerWin_mean
end
end Uniform2752.Machine
