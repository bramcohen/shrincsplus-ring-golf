import Alias29ExternalMean
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
open ShrincsGolfCandidate.CodeW
open Distinct
variable (u : Key)
def atPlace (j : Place) (xs : List Answer) := volume (Census.tier j) (gathered xs j)
def density (xs : List Answer) := u.m.law.ev fun j => atPlace j xs
theorem dens_nn (xs : List Answer) : 0 ≤ density u xs :=
  sum_nonneg fun j _ => mul_nonneg (u.m.law.pos _) (umean_nonneg fun _ => ite_nonneg zero_le_one le_rfl)

theorem cov_now (xs : List Answer) :
    cov (config u.model.game) event xs = ENNReal.ofReal (density u xs:ℝ) := by
  let f := fun j x => if Event.onSet (Census.tier j) (gathered xs j) x then (1:ℚ) else 0
  have hf (j x) : 0 ≤ f j x := by unfold f;split <;> norm_num
  have h := law_draw u.m u.t f hf
  rw [draw_eq] at h
  refine Eq.trans ?_ h
  unfold cov
  apply congrArg (expectedValue (dist u.m u.t))
  funext x
  by_cases v : event xs x
  · rw [ind_of v]; unfold event at v
    simp only [f,if_pos v,Rat.cast_one,ENNReal.ofReal_one]
  · rw [ind_of_not v]; unfold event at v
    simp only [f,if_neg v,Rat.cast_zero,ENNReal.ofReal_zero]

def marginal (j : Place) (c : Place → ℕ) (H : Body c) := share (Census.tier j) (H j)
theorem marginal_eq (j : Place) (xs : List Answer) :
    collect (marginal j) xs (fun _ => 0) default = atPlace j xs := by
  unfold marginal
  simp only [share_eq]
  exact collect_start _ _ _

theorem marginal_mean (j : Place) (n : ℕ) :
    batch (Load.conditionalDraw u.m u.t) (marginal j) n (fun _ => 0) default =
      Distinct.single (u.m.law.wt j) (full (Census.tier j)) n 0 := by
  rw [Load.conditioned]
  have d (c : Place → ℕ) : umean (Body c) (marginal j c) = full (Census.tier j) (c j) :=
    FitsCert.one (fun i => Bucket (c i)) j (share (Census.tier j))
  simp only [d]
  exact Distinct.first u.m.law j (full (Census.tier j)) n (fun _ => 0)

theorem average_eq (n : ℕ) (s : Sample (sampleList (dist u.m u.t) n)) :
    s.law.ev (fun i => density u (s.out i)) = average u n := by
  have e (j : Place) : s.law.ev (fun i => atPlace j (s.out i)) =
      Distinct.single (u.m.law.wt j) (full (Census.tier j)) n 0 := by
    have hn (c H) : 0 ≤ marginal j c H := share_nn _ _
    have r := collect_law u.m u.t (marginal j) hn n (fun _ => 0) default
    simp only [marginal_eq] at r
    have a (xs) : 0 ≤ atPlace j xs :=
      umean_nonneg fun _ => ite_nonneg zero_le_one le_rfl
    have b := (s.lift (atPlace j) a).trans r
    exact (Rat.cast_injective (α:=ℝ) ((ENNReal.ofReal_eq_ofReal_iff
      (Rat.cast_nonneg.mpr (sum_nonneg fun i _ => mul_nonneg (s.law.pos i) (a _)))
      (Rat.cast_nonneg.mpr (batch_nn u.m u.t _ hn _ _ _))).mp b)).trans (marginal_mean u j n)
  unfold average density
  simp only [Law.ev,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←e j,Law.ev,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_nn (n : ℕ) : 0 ≤ average u n := by
  let s := Classical.choice (represented (sampleList (dist u.m u.t) n))
  rw [←average_eq u n s]
  exact sum_nonneg fun i _ => mul_nonneg (s.law.pos i) (dens_nn _ _)

theorem cov_mean (n : ℕ) :
    expectedValue (sampleList (dist u.m u.t) n) (cov (config u.model.game) event) =
      ENNReal.ofReal (average u n:ℝ) := by
  let s := Classical.choice (represented (sampleList (dist u.m u.t) n))
  rw [←average_eq u n s,s.lift (density u) (dens_nn u),funext (cov_now u)]
#print axioms cov_mean
end
end Short2755.Primary.RootGame.Alias29.External
