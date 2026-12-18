import RootEarlySample
import RootEarlyMix
namespace Short2755.Primary.RootGame.Counter92
open Windows Coverage Credit RateAudit Finset
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {Msg D : Type} [Fintype Msg] [DecidableEq Msg]
    (T : ℕ) (acc : ProbComp Bool) (dist : ProbComp D) (oth : ProbComp Bool)
    (adv : Adv Salt Msg D) (q l : ℕ)

/-- The full adaptive computation, with no identification hypothesis. -/
def actual : Sample (detGame (params T acc dist oth) adv q l) :=
  Classical.choice (represented _)

local notation "r" => actual T acc dist oth adv q l

theorem actualMoments : HasMoments (r).law q (fun i => ((r).out i).early.length) :=
  moments T acc dist oth adv q l (r).law _ (fun f hf =>
    (r).lift (fun c => f c.early.length) (fun _ => hf _))

/-- All weights of this sample are strictly positive, so the support result
    applies everywhere and the count is exactly the terminal list length. -/
def actualCount : FactorialCount (r).law q where
  n i := ((r).out i).early.length
  bounded i := (actualMoments T acc dist oth adv q l).support i ((r).pos i).ne'
  moments := actualMoments T acc dist oth adv q l

theorem actualBound {w : Row} (ok : OK .equal w)
    (z : (r).I → ℚ) (hz : (r).law.ev (fun i => (z i)^2) ≤ w.second)
    (lo : w.lo ≤ q) (hi : q ≤ w.hi) :
    (r).law.ev (fun i => if w.cap < ((r).out i).early.length then 1 else
      2*(((r).out i).early.length : ℚ)*z i) ≤ q*early131 w :=
  fmBound (actualCount T acc dist oth adv q l) ok z hz lo hi

variable {I : Type} [Fintype I] (μ : Law I)

/-- The same count theorem when the outer state is sampled first. Both the
    strategy and the response distributions may depend on that state. -/
def onTrial (A : I → ProbComp Bool) (B : I → ProbComp D) (C : I → ProbComp Bool)
    (play : I → Adv Salt Msg D) :
    FactorialCount (jointLaw μ (fun i => (actual T (A i) (B i) (C i) (play i) q l).law)) q :=
  jointLaw.count μ _ (fun i => actualCount T (A i) (B i) (C i) (play i) q l)

#print axioms actualCount
#print axioms actualBound
#print axioms onTrial
end
end Short2755.Primary.RootGame.Counter92
