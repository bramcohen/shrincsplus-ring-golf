import Alias29ColumnExchange
namespace Short2755.Primary.RootGame.Alias29.External.Experiment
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

theorem coins {A : Type} (h : Hash) (p : ProbComp A) (u : ℕ) :
    runFixed h (liftM p : OracleComp World A) u = p >>= fun a => pure (a,u) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [runFixed_pure]
  | query_bind q k ih =>
      rw [liftM_bind]
      change runFixed h ((liftM (World.query (.inl q)) : OracleComp World _) >>= _) u = _
      rw [runFixed_query,bind_assoc]
      exact bind_congr ih

variable (ideal : Algorithms) (player : Player) (Q : ℕ)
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

theorem tableMean (D : Finset Query) (f : (D → Ans) → ℚ) (hf : ∀ x, 0 ≤ f x) :
    expectedValue (tableDraw D) (fun x => ENNReal.ofReal (f x : ℝ)) =
      ENNReal.ofReal (umean (D → Ans) f : ℝ) := by
  have hp : 0 < (Fintype.card (D → Ans) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [expectedValue_def,tsum_fintype,umean,Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,
    ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_sum_of_nonneg
      (fun x _ => Rat.cast_nonneg.mpr (hf x)), ENNReal.ofReal_natCast]
  simp only [tableDraw,@probOutput_uniformSample _ (tableSampler D),
    div_eq_mul_inv,mul_comm]
  rw [←sum_mul,mul_comm]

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
end Short2755.Primary.RootGame.Alias29.External.Experiment
