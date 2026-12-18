import RootPrefixOmit
import PrefixFold
namespace Short2755.Primary.RootGame.Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset CountCert
open Grid.Join.CoverageSplit
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {G D : Type} [DecidableEq G] (R : Prm G D) (a : Bad) (read : D → P × Choice)

def physical (b : List D) (d : D) :=
  RootPrice.passes (16*2^(cls (read d).1).val)
    {h | h ∈ gather read (read d).1 b []} (read d).2

theorem memGather (j : P) (b : List D) (x : Choice) (H : List Choice) :
    x ∈ gather read j b H ↔ x ∈ H ∨ ∃ d ∈ b, read d = (j,x) := by
  induction b generalizing H with
  | nil => simp [gather]
  | cons d b ih =>
    rw [gather,ih]
    by_cases e : (read d).1 = j
    · simp [e,Prod.ext_iff]; grind
    · have ne : read d ≠ (j,x) := fun h => e (congrArg Prod.fst h)
      simp [e,ne]

theorem physicalMono (b c : List D) (d : D) (sub : ∀ y ∈ b, y ∈ c) :
    physical read b d → physical read c d := by
  apply PrefixMean.survives
  intro x h
  exact (memGather read _ c x []).mpr (((memGather read _ b x []).mp h).imp_right
    (fun ⟨y,hy,e⟩ => ⟨y,sub _ hy,e⟩))

variable (hd : Gives (draw a) R.dist read)
omit [DecidableEq G] in
include hd in
theorem covNow (b : List D) :
    cov R (physical read) b = ENNReal.ofReal (((draw a).ev (fun j =>
      PrefixMean.full (cls j) (gather read j b []))) : ℝ) := by
  let f := fun j x => if RootPrice.passes (16*2^(cls j).val)
    {h | h ∈ gather read j b []} x then (1:ℚ) else 0
  refine Eq.trans ?_ (hd f (by intro j x; unfold f; split <;> norm_num))
  unfold cov
  apply congrArg
  funext d
  unfold physical f
  split
  next h => rw [ind_of h]; norm_num
  next h => rw [ind_of_not h]; norm_num

omit [DecidableEq G] in
include hd in
theorem covMean (n : ℕ) :
    expectedValue (sampleList R.dist n) (cov R (physical read)) =
      ENNReal.ofReal (PrefixMean.average a n : ℝ) := by
  let s := Classical.choice (represented (sampleList R.dist n))
  let f := fun j b => PrefixMean.full (cls j) (gather read j b [])
  have nn (j : P) (b : List D) : 0 ≤ f j b := PrefixMean.positive _ _
  have eq (j : P) : s.law.ev (fun i => f j (s.out i)) =
      single ((draw a).wt j) (fun m => HighTail.hits (PrefixMean.full (cls j)) m []) n 0 := by
    rw [←HighTail.project (draw a) j _ n []]
    have e := (s.lift (f j) (nn j)).trans (gatherLaw (draw a) R.dist read j hd
      (PrefixMean.full (cls j)) (PrefixMean.positive _) n [])
    exact Rat.cast_injective (α:=ℝ) ((ENNReal.ofReal_eq_ofReal_iff
      (Rat.cast_nonneg.mpr (sum_nonneg fun i _ => mul_nonneg (s.law.pos i) (nn _ _)))
      (Rat.cast_nonneg.mpr (HighTail.bucketNN (draw a) j _ (PrefixMean.positive _) _ _))).mp e)
  have e := s.lift (fun b => (draw a).ev (fun j => f j b))
    (fun _ => sum_nonneg fun j _ => mul_nonneg ((draw a).pos _) (nn _ _))
  rw [funext (covNow R a read hd)]
  refine e.symm.trans ?_
  apply congrArg ENNReal.ofReal
  apply congrArg (fun x : ℚ => (x:ℝ))
  unfold PrefixMean.average
  simp only [Law.ev,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←eq j,Law.ev,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
#print axioms physicalMono
#print axioms covMean
end
end Short2755.Primary.RootGame.Counter92
