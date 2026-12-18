import Alias29ColumnOrdered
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
open _root_.Alias29.Shortage
structure Screen (ideal : Algorithms) (player : Player) (Q : ℕ) where
  D : Finset Query
  A : Type
  setup : Final.Setup D A
  includes : domain ideal player ⊆ D
  other : Pay D
  pos : ∀ z v y, 0 ≤ other z v y
  bound : expectedValue (original D) (charged D other) ≤
      ENNReal.ofReal (Stopped.otherExtras Q:ℝ)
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
    (Experiment.actual lower (Final.search setup).plan (remaining ideal player Q D (Final.search setup).order ((Final.search setup).total other)) k -
      gap k - exceptional k)
  rest : expectedValue keys exceptional ≤ ENNReal.ofReal (residualBudget:ℝ)
  small : expectedValue keys gap ≤ ENNReal.ofReal (lossCap (Q-2):ℝ)

variable {ideal : Algorithms} {player : Player} {Q : ℕ}
def Screen.audit (s : Screen ideal player Q) : Audit ideal player Q :=
  letI := s.finite
  letI := s.dec
  ⟨s.D,(Final.search s.setup).paid ideal player Q s.includes (Final.linked s.setup)
      s.other s.pos s.bound,
    s.K,s.Msg,s.keys,s.lower,s.prior,s.f,s.u,s.adv,s.n,s.hn,s.laws,s.gap,s.exceptional,
    s.traces,s.rest,s.small⟩
variable {B : Type} [Fintype B] {g : Load.Grid B} {c : Load.Charges}
    {x : Load.TableLaw g} {y : Load.HighLaw c} {a d : ℚ} (L : Ledger x y a d)
include L in
theorem Ledger.screened
    (red : ∀ player Q, 3 ≤ Q → Q ≤ 2^127 → Nonempty (Screen (machinePrograms candidate) player Q)) :
    candidate.Security := by
  apply L.direct
  intro player Q lo hi
  exact (red player Q lo hi).map Screen.audit
#print axioms Ledger.screened
end
end Short2755.Primary.RootGame.Alias29.External
