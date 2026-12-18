import RootEarlyBatch
import HighStream
namespace Short2755.Primary.RootGame.Counter92
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset CountCert
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv sampleList sampleList_append ev_congr_S)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 10000
variable {D J : Type} [Fintype J] [DecidableEq J]
    (ρ : Law J) (dist : ProbComp D) (read : D → J × Choice) (j : J)

def gather : List D → List Choice → List Choice
  | [],H => H
  | d::ds,H => gather ds (if (read d).1 = j then (read d).2::H else H)

theorem gatherLaw (hd : Gives ρ dist read) (g : List Choice → ℚ)
    (nn : ∀ H, 0 ≤ g H) (n : ℕ) (H : List Choice) :
    expectedValue (sampleList dist n) (fun ds => ENNReal.ofReal (g (gather read j ds H) : ℝ)) =
      ENNReal.ofReal (HighTail.bucket ρ j g n H : ℝ) := by
  induction n generalizing H with
  | zero => simp only [sampleList,expectedValue_pure,gather,HighTail.bucket]
  | succ n ih =>
    simp only [sampleList,expectedValue_bind,expectedValue_pure,gather,HighTail.bucket]
    simp_rw [ih]
    exact hd (fun k x => HighTail.bucket ρ j g n (if k = j then x::H else H))
      (fun _ _ => HighTail.bucketNN ρ j g nn _ _)

variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
    (T : ℕ) (acc oth : ProbComp Bool) (adv : Adv Salt Msg D) (q l m : ℕ)
local notation "R" => tapeSample T acc dist oth adv q l m
def atPosition (i : (R).I) :=
  gather read j (((R).out i).1 ++ ((R).out i).2.1) []

theorem bucketPrice (hd : Gives ρ dist read) (g : List Choice → ℚ)
    (nn : ∀ H, 0 ≤ g H) :
    (R).law.ev (fun i => g (atPosition dist read j T acc oth adv q l m i)) =
      single (ρ.wt j) (fun n => HighTail.hits g n []) (l+m) 0 := by
  rw [←HighTail.project ρ j g (l+m) []]
  have eq := blindTapeLaw T acc dist oth adv q l m
    (fun ds => g (gather read j ds [])) (fun _ => nn _)
  have eq' := gatherLaw ρ dist read j hd g nn (l+m) []
  rw [ev_congr_S (sampleList_append dist l m).symm] at eq'
  simp only [expectedValue_bind,expectedValue_pure] at eq'
  have hp : 0 ≤ (R).law.ev (fun i => g (atPosition dist read j T acc oth adv q l m i)) :=
    sum_nonneg fun i _ => mul_nonneg ((R).law.pos _) (nn _)
  exact Rat.cast_injective (α:=ℝ) ((ENNReal.ofReal_eq_ofReal_iff
    (Rat.cast_nonneg.mpr hp) (Rat.cast_nonneg.mpr (HighTail.bucketNN ρ j g nn _ _))).mp
    (eq.trans eq'))
#print axioms bucketPrice
end
end Short2755.Primary.RootGame.Counter92
