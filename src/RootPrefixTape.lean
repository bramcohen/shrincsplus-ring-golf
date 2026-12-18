import RootHighTape
namespace Short2755.Primary.RootGame.Counter92
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset CountCert
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv sampleList sampleList_append ev_congr_S ev_const)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 10000
variable {D J : Type} [Fintype J] [DecidableEq J]
    (ρ : Law J) (dist : ProbComp D) (read : D → J × Choice) (j : J)

theorem takeLaw (l q : ℕ) (f : List D → ℝ≥0∞) :
    expectedValue (sampleList dist l) (fun b => f (b.take q)) =
      expectedValue (sampleList dist (min q l)) f := by
  induction l generalizing q f with
  | zero => simp [sampleList]
  | succ n ih =>
    cases q with
    | zero => simp only [List.take_zero,ev_const,Nat.zero_min,sampleList,expectedValue_pure]
    | succ q =>
      rw [show min (q+1) (n+1) = min q n + 1 by omega]
      simp only [sampleList,expectedValue_bind,expectedValue_pure,List.take_succ_cons]
      exact congrArg (expectedValue dist) (funext fun x => ih q (fun t => f (x::t)))

variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
    (T : ℕ) (acc oth : ProbComp Bool) (adv : Adv Salt Msg D) (q l m : ℕ)
local notation "R" => tapeSample T acc dist oth adv q l m
def prefixAt (i : (R).I) :=
  gather read j ((((R).out i).1.take q) ++ ((R).out i).2.1) []

theorem prefixPrice (hd : Gives ρ dist read) (g : List Choice → ℚ)
    (nn : ∀ H, 0 ≤ g H) :
    (R).law.ev (fun i => g (prefixAt dist read j T acc oth adv q l m i)) =
      single (ρ.wt j) (fun n => HighTail.hits g n []) (min q l+m) 0 := by
  rw [←HighTail.project ρ j g (min q l+m) []]
  have eq := (R).lift (fun t => g (gather read j (t.1.take q ++ t.2.1) [])) (fun _ => nn _)
  simp only [blind,expectedValue_bind,expectedValue_pure,ev_const] at eq
  have h := takeLaw dist l q (fun b => expectedValue (sampleList dist m)
    (fun e => ENNReal.ofReal (g (gather read j (b ++ e) []) : ℝ)))
  have eq' := gatherLaw ρ dist read j hd g nn (min q l+m) []
  rw [ev_congr_S (sampleList_append dist (min q l) m).symm] at eq'
  simp only [expectedValue_bind,expectedValue_pure] at eq'
  have hp : 0 ≤ (R).law.ev (fun i => g (prefixAt dist read j T acc oth adv q l m i)) :=
    sum_nonneg fun i _ => mul_nonneg ((R).law.pos _) (nn _)
  exact Rat.cast_injective (α:=ℝ) ((ENNReal.ofReal_eq_ofReal_iff
    (Rat.cast_nonneg.mpr hp) (Rat.cast_nonneg.mpr (HighTail.bucketNN ρ j g nn _ _))).mp
    ((eq.trans h).trans eq'))
#print axioms prefixPrice
end
end Short2755.Primary.RootGame.Counter92
