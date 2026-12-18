import Alias29ColumnReseed
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset
open Counter92 (Salt)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open _root_.Alias29.Digest Batch
open CellChoice.Build CellChoice.Build.KeyTail
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.Contest _root_.Alias29.Images ShrincsGolf
open Experiment
variable (ideal : Algorithms) (player : Player) (Q : ℕ) (D : Finset Query)
def remaining (order : Order D) (loss : Pay D) : Pay D :=
  fun z v y => max 0 (routed ideal player Q D order z v y - loss z v y)

/-- Everything needed about the actual table and program, before switching
to the histories. Only failed top selection needs a separate pointwise check. -/
structure Routing where
  includes : domain ideal player ⊆ D
  order : Order D
  plan : Seed D → Column.Top.Plan Sites
  loss : Pay D
  pos : ∀ z v y, 0 ≤ loss z v y
  failure : ∀ z v, chosen D plan z v = false → ∀ y,
    routed ideal player Q D order z v y ≤ loss z v y
  expense : expectedValue (original D) (charged D loss) ≤ ENNReal.ofReal (Stopped.extras Q:ℝ)

variable {ideal player Q D}
theorem Routing.transfer (r : Routing ideal player Q D) {K : Type}
    (keys : ProbComp K) (lower : K → ProbComp (Seed D))
    (prior : 𝒮[keys >>= lower] = 𝒮[original D]) :
    Pr[wins Q | experiment ideal player] ≤
      externalSearch keys lower r.plan (remaining ideal player Q D r.order r.loss) +
      ENNReal.ofReal (Stopped.extras Q:ℝ) := by
  rw [reinsert ideal player Q D r.includes r.order,externalSearch,ev_congr_S prior]
  apply le_trans _ (add_le_add le_rfl r.expense)
  rw [←expectedValue_add]
  apply expectedValue_mono
  intro z
  apply split_charge ideal player Q D r.plan _ r.order r.loss (fun _ _ _ => le_max_left _ _)
  intro a b c
  cases e : chosen D r.plan a b with
  | false => simpa only [Bool.false_eq_true,if_false,zero_add] using r.failure a b e c
  | true =>
    simp only [if_true,remaining]
    exact sub_le_iff_le_add.mp (le_max_right _ _)

structure Audit (ideal : Algorithms) (player : Player) (Q : ℕ) where
  D : Finset Query
  r : Routing ideal player Q D
  K : Type
  Msg : Type
  [finite : Fintype Msg]
  [dec : DecidableEq Msg]
  keys : ProbComp K
  lower : K → ProbComp (Seed D)
  prior : 𝒮[keys >>= lower] = 𝒮[original D]
  f : K → Failures
  u : K → Key
  adv : K → Adv Salt Msg Answer
  n : ℕ
  hn : n ≤ 2^41
  laws : Laws keys f
  gap : K → ℝ≥0∞
  exceptional : K → ℝ≥0∞
  traces : ∀ k, Charged f u adv (Q-2) n k
    (Experiment.actual lower r.plan (remaining ideal player Q D r.order r.loss) k -
      gap k - exceptional k)
  rest : expectedValue keys exceptional ≤ ENNReal.ofReal (residualBudget:ℝ)
  small : expectedValue keys gap ≤ ENNReal.ofReal (lossCap (Q-2):ℝ)

def Audit.reduce (a : Audit ideal player Q) : Reduction ideal player Q :=
  letI := a.finite
  letI := a.dec
  ⟨a.K,Seed a.D,a.Msg,a.keys,a.f,a.u,a.adv,a.n,a.lower,a.r.plan,
    remaining ideal player Q a.D a.r.order a.r.loss,fun _ _ _ => le_max_left _ _,
    a.hn,a.laws,a.gap,a.exceptional,a.traces,a.rest,a.small,a.r.transfer a.keys a.lower a.prior⟩

variable {B : Type} [Fintype B] {g : Load.Grid B} {c : Load.Charges}
    {x : Load.TableLaw g} {y : Load.HighLaw c} {a d : ℚ} (L : Ledger x y a d)
include L in
theorem Ledger.audited (ideal : Algorithms)
    (out : ∀ (h : Hash) (p : Program) (input : Input candidate.sizes p),
      (evalWithAnswerFn h (candidate.run p input)).output = evalWithAnswerFn h (ideal p input))
    (fund : ∀ (h : Hash) (p : Program) (input : Input candidate.sizes p),
      calls h (ideal p input) ≤ calls h (candidate.run p input))
    (kg : ∀ h sk, 3 ≤ calls h (ideal .keygen sk))
    (red : ∀ player Q, 3 ≤ Q → Q ≤ 2^127 → Nonempty (Audit ideal player Q)) :
    candidate.Security := by
  apply L.security ideal out fund kg
  exact fun player Q lo hi => (red player Q lo hi).map Audit.reduce
#print axioms Ledger.audited
end
end Short2755.Primary.RootGame.Alias29.External
