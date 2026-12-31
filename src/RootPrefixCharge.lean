import RootPrefixCov
namespace Short2755.Primary.RootGame.Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset CountCert
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
variable {D Msg : Type} [DecidableEq Msg] (a : Bad)
    (T : ℕ) (acc : ProbComp Bool) (dist : ProbComp D) (oth : ProbComp Bool)
    (adv : Adv Salt Msg D) (q L N : ℕ) (read : D → P × Choice)
local notation "R" => tapeSample T acc dist oth adv q L N
local notation "P₀" => params T acc dist oth

def omittedFlag (k : ℕ) (b e : List D) : ℚ :=
  if Xk (physical read) (b.take q) e k then 1 else 0


def marked (m : ℕ) (i : (R).I) :=
  ∑ k ∈ range m, omittedFlag q read k ((R).out i).1 ((R).out i).2.1

end
end Short2755.Primary.RootGame.Counter92
