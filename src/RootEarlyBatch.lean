import RootEarlyCondition
import RootEarlyBlind
namespace Short2755.Primary.RootGame.Counter92
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset CountCert
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv sampleList sampleList_append ev_congr_S)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {D J : Type} [Fintype J] [DecidableEq J]
    (ρ : Law J) (dist : ProbComp D) (read : D → J × Choice)

def step (f : J → Choice → ℚ) := ρ.ev (fun j => umean Choice (f j))

def Gives : Prop :=
  ∀ f : J → Choice → ℚ, (∀ j x, 0 ≤ f j x) →
    expectedValue dist (fun d => ENNReal.ofReal (f (read d).1 (read d).2 : ℝ)) =
      ENNReal.ofReal (step ρ f : ℝ)

def collect : List D → (c : J → ℕ) → Body c → FitsCert.Sample J
  | [],c,H => record c H
  | d::ds,c,H => collect ds (tick c (read d).1) (insertAt c (read d).1 H (read d).2)

theorem batchPos (g : FitsCert.Sample J → ℚ) (hg : ∀ s, 0 ≤ g s)
    (n : ℕ) (c : J → ℕ) (H : Body c) : 0 ≤ batch (step ρ) g n c H := by
  induction n generalizing c with
  | zero => exact hg _
  | succ n ih =>
    rw [batch,step,Law.ev]
    exact sum_nonneg fun j _ => mul_nonneg (ρ.pos _) (umean_nonneg (fun x => ih _ _))

theorem collectLaw (hd : Gives ρ dist read) (g : FitsCert.Sample J → ℚ)
    (hg : ∀ s, 0 ≤ g s) (n : ℕ) (c : J → ℕ) (H : Body c) :
    expectedValue (sampleList dist n) (fun ds => ENNReal.ofReal (g (collect read ds c H) : ℝ)) =
      ENNReal.ofReal (batch (step ρ) g n c H : ℝ) := by
  induction n generalizing c with
  | zero => simp only [sampleList,expectedValue_pure,collect,batch]
  | succ n ih =>
    simp only [sampleList,expectedValue_bind,expectedValue_pure,collect,batch]
    simp_rw [ih]
    exact hd (fun j x => batch (step ρ) g n (tick c j) (insertAt c j H x))
      (fun _ _ => batchPos ρ g hg _ _ _)

variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
    (T : ℕ) (acc oth : ProbComp Bool) (adv : Adv Salt Msg D) (q l m : ℕ)
local notation "R" => tapeSample T acc dist oth adv q l m
def transcript (i : (R).I) :=
  collect read (((R).out i).1 ++ ((R).out i).2.1) (fun _ => 0) default

theorem collected (hd : Gives ρ dist read) (g : FitsCert.Sample J → ℚ)
    (hg : ∀ s, 0 ≤ g s) :
    (R).law.ev (fun i => g (transcript dist read T acc oth adv q l m i)) =
      batch (step ρ) g (l+m) (fun _ => 0) default := by
  have eq := blindTapeLaw T acc dist oth adv q l m
    (fun ds => g (collect read ds (fun _ => 0) default)) (fun _ => hg _)
  have eq' := collectLaw ρ dist read hd g hg (l+m) (fun _ => 0) default
  rw [ev_congr_S (sampleList_append dist l m).symm] at eq'
  simp only [expectedValue_bind,expectedValue_pure] at eq'
  have hp : 0 ≤ (R).law.ev (fun i => g (transcript dist read T acc oth adv q l m i)) :=
    sum_nonneg fun i _ => mul_nonneg ((R).law.pos _) (hg _)
  exact Rat.cast_injective (α:=ℝ) ((ENNReal.ofReal_eq_ofReal_iff
    (Rat.cast_nonneg.mpr hp) (Rat.cast_nonneg.mpr (batchPos ρ g hg _ _ _))).mp (eq.trans eq'))

variable {K : Type} [Fintype K]

theorem streamProjection (hd : Gives ρ dist read) (k : K) (g : K × FitsCert.Sample J → ℚ) :
    (R).law.ev (fun i => g (k,transcript dist read T acc oth adv q l m i)) =
      (FitsCert.after ρ k (l+m) (fun _ => 0)).ev g := by
  have pos (f : K × FitsCert.Sample J → ℚ) (hf : ∀ x, 0 ≤ f x) :
      (R).law.ev (fun i => f (k,transcript dist read T acc oth adv q l m i)) =
        (FitsCert.after ρ k (l+m) (fun _ => 0)).ev f := by
    rw [collected ρ dist read T acc oth adv q l m hd (fun s => f (k,s)) (fun s => hf _),
      batchStart (step ρ) ρ 1 (fun _ => (one_mul _).symm),one_pow,one_mul,afterEv]
  let a := fun x => max (g x) 0
  let b := fun x => max (-g x) 0
  have e : g = fun x => a x - b x := by
    funext x
    unfold a b
    simp only [max_def]
    split <;> split <;> linarith
  rw [e,RootGame.sub,RootGame.sub,pos a (fun _ => le_max_right _ _),pos b (fun _ => le_max_right _ _)]
#print axioms streamProjection
end
end Short2755.Primary.RootGame.Counter92
