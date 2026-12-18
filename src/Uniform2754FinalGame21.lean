import Alias29ColumnEager
namespace Short2755.Primary.RootGame.Alias29.External.InstallGame
open Windows RateAudit Finset Counter92 ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 17000
set_option exponentiation.threshold 10000
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.Contest ShrincsGolf

open Experiment (coins tableMean)
variable {sz : Sizes} (ideal : Programs sz) (player : Adversary sz) (Q : ℕ)
def after (sk : SecretKey) : OracleComp World Bool := do
  let some pk ← liftM (ideal .keygen sk) | return false
  let (final, log) ← _root_.Alias29.Contest.interact ideal sk player pk
  let some forgery := final | return false
  let forged ← liftM (checkForgery ideal pk log forgery)
  return decide log.WithinLifetime && forged

def wins (r : Bool × ℕ) := r.1 = true ∧ r.2 ≤ Q
def withKey (sk : SecretKey) (h : Hash) :=
  chance (runFixed h (after ideal player sk) 0) (wins Q)
def domain := footprint (count (game ideal player) 0)

theorem eager (D : Finset Query) (ok : domain ideal player ⊆ D) :
    Pr[wins Q | experiment ideal player] =
      expectedValue ($ᵗ SecretKey : ProbComp SecretKey) (fun sk => ENNReal.ofReal
        (umean (D → Ans) (fun x => withKey ideal player Q sk (extend D ∅ x)):ℝ)) := by
  rw [experiment,←shared_count_eq_counted,←probEvent_evalSPMF,shared_eager _ D ok,
    probEvent_evalSPMF,probEvent_bind_eq_expectedValue]
  have eq (h : Hash) : Pr[wins Q | runFixed h (game ideal player) 0] =
      expectedValue ($ᵗ SecretKey : ProbComp SecretKey) fun sk =>
        ENNReal.ofReal (withKey ideal player Q sk h:ℝ) := by
    unfold game
    rw [runFixed_bind,coins,bind_assoc,probEvent_bind_eq_expectedValue]
    apply congrArg (expectedValue _)
    funext sk
    rw [pure_bind,probEvent_eq_ev_ind]
    unfold withKey after
    rw [(chance_ok _ _).2.2]
    dsimp only
    apply congrArg (fun p => expectedValue (runFixed h p 0) (fun x => ind (wins Q x)))
    apply bind_congr
    rintro (_|pk)
    · rfl
    apply bind_congr
    rintro ⟨(_|forgery),log⟩ <;> rfl
  change expectedValue (tableDraw D) (fun g => Pr[wins Q | runFixed (extend D ∅ g) (game ideal player) 0]) = _
  simp only [eq]
  rw [ev_swap]
  apply congrArg (expectedValue _)
  funext sk
  exact tableMean D _ fun _ => (chance_ok _ _).1
#print axioms eager
end
end Short2755.Primary.RootGame.Alias29.External.InstallGame
