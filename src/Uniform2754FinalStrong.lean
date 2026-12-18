import Uniform2754FinalUsable
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)

structure Spec extends Input where
  m : Mask (Fin 512)
def Spec.key (u : Spec) : Key := ⟨u.m,fun _ _ _ _ _ => 0,u.oth,u.other⟩
def Spec.game (u : Spec) : Game Answer :=
  ⟨Draw2754.pass u.m u.t,Draw2754.dist u.m u.t,u.oth,Wide.Scan2754.event,Wide.Scan2754.event_mono,u.other⟩
variable (m : Mask (Fin 512)) (t : Carry)
theorem draw_eq (f : Place → Ticket → ℚ) :
    Draw2754.conditionalDraw m t f = m.law.ev (fun j => umean Ticket (f j)) := by
  rw [Draw2754.conditionalDraw,exactDraw,mul_div_cancel_left₀ _ (Draw2754.pos m).ne']

variable (g : (c : Place → ℕ) → Body c → ℚ) (hg : ∀ c H, 0 ≤ g c H)
local notation "B" => batch (Draw2754.conditionalDraw m t)
include hg in
theorem batch_nn (n : ℕ) (c : Place → ℕ) (H : Body c) : 0 ≤ (B) g n c H := by
  induction n generalizing c with
  | zero => exact hg _ _
  | succ n ih =>
    rw [batch,draw_eq,Law.ev]
    exact sum_nonneg fun j _ => mul_nonneg (m.law.pos _) (umean_nonneg (fun x => ih _ _))

include hg in
theorem collect_law (n : ℕ) (c : Place → ℕ) (H : Body c) :
    expectedValue (sampleList (Draw2754.dist m t) n) (fun xs => ENNReal.ofReal (Wide.Scan2754.collect g xs c H:ℝ)) =
      ENNReal.ofReal ((B) g n c H:ℝ) := by
  induction n generalizing c with
  | zero => simp only [sampleList,expectedValue_pure,Wide.Scan2754.collect,batch]
  | succ n ih =>
    simp only [sampleList,expectedValue_bind,expectedValue_pure,Wide.Scan2754.collect,batch]
    simp_rw [ih]
    exact Draw2754.law_draw m t (fun j x => (B) g n (tick c j) (insertAt c j H x))
      (fun _ _ => batch_nn m t g hg _ _ _)


theorem conditioned (g : (c : Place → ℕ) → Body c → ℚ) (n : ℕ) :
    batch (Draw2754.conditionalDraw m t) g n (fun _ => 0) default =
    roll m.law (fun u => umean (Body u) (g u)) n (fun _ => 0) := by
  have eq (f : Place → Ticket → ℚ) :
      Draw2754.conditionalDraw m t f = 1*m.law.ev (fun j => umean Ticket (f j)) := by
    rw [draw_eq,one_mul]
  simpa only [one_pow,one_mul] using batchStart _ _ _ eq g n
variable (u : Spec)
def density (xs : List Answer) := u.m.law.ev fun j => Wide.Scan2754.atPlace j xs
theorem dens_nn (xs : List Answer) : 0 ≤ density u xs :=
  sum_nonneg fun j _ => mul_nonneg (u.m.law.pos _) (umean_nonneg fun _ => ite_nonneg zero_le_one le_rfl)

theorem cov_now (xs : List Answer) :
    cov (config u.game) Wide.Scan2754.event xs = ENNReal.ofReal (density u xs:ℝ) := by
  let f := fun j x => if Event.onSet (Census.tier j) (Wide.Scan2754.gathered xs j) x then (1:ℚ) else 0
  have hf (j x) : 0 ≤ f j x := by unfold f;split <;> norm_num
  have h := Draw2754.law_draw u.m u.t f hf
  rw [draw_eq] at h
  refine Eq.trans ?_ h
  unfold cov
  apply congrArg (expectedValue (Draw2754.dist u.m u.t))
  funext x
  by_cases v : Wide.Scan2754.event xs x
  · rw [ind_of v]; unfold Wide.Scan2754.event at v
    simp only [f,if_pos v,Rat.cast_one,ENNReal.ofReal_one]
  · rw [ind_of_not v]; unfold Wide.Scan2754.event at v
    simp only [f,if_neg v,Rat.cast_zero,ENNReal.ofReal_zero]

theorem marginal_mean (j : Place) (n : ℕ) :
    batch (Draw2754.conditionalDraw u.m u.t) (marginal j) n (fun _ => 0) default =
      Distinct.single (u.m.law.wt j) (full (Census.tier j)) n 0 := by
  rw [conditioned]
  have d (c : Place → ℕ) : umean (Body c) (marginal j c) = full (Census.tier j) (c j) :=
    FitsCert.one (fun i => Bucket (c i)) j (share (Census.tier j))
  simp only [d]
  exact Distinct.first u.m.law j (full (Census.tier j)) n (fun _ => 0)

theorem average_eq (n : ℕ) (s : Sample (sampleList (Draw2754.dist u.m u.t) n)) :
    s.law.ev (fun i => density u (s.out i)) = average u.key n := by
  have e (j : Place) : s.law.ev (fun i => Wide.Scan2754.atPlace j (s.out i)) =
      Distinct.single (u.m.law.wt j) (full (Census.tier j)) n 0 := by
    have hn (c H) : 0 ≤ marginal j c H := share_nn _ _
    have r := collect_law u.m u.t (marginal j) hn n (fun _ => 0) default
    simp only [Wide.Scan2754.marginal_eq] at r
    have a (xs) : 0 ≤ Wide.Scan2754.atPlace j xs :=
      umean_nonneg fun _ => ite_nonneg zero_le_one le_rfl
    have b := (s.lift (Wide.Scan2754.atPlace j) a).trans r
    exact (Rat.cast_injective (α:=ℝ) ((ENNReal.ofReal_eq_ofReal_iff
      (Rat.cast_nonneg.mpr (sum_nonneg fun i _ => mul_nonneg (s.law.pos i) (a _)))
      (Rat.cast_nonneg.mpr (batch_nn u.m u.t _ hn _ _ _))).mp b)).trans (marginal_mean u j n)
  unfold average density Spec.key
  simp only [Law.ev,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←e j,Law.ev,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_nn (n : ℕ) : 0 ≤ average u.key n := by
  let s := Classical.choice (represented (sampleList (Draw2754.dist u.m u.t) n))
  rw [←average_eq u n s]
  exact sum_nonneg fun i _ => mul_nonneg (s.law.pos i) (dens_nn _ _)

theorem cov_mean (n : ℕ) :
    expectedValue (sampleList (Draw2754.dist u.m u.t) n) (cov (config u.game) Wide.Scan2754.event) =
      ENNReal.ofReal (average u.key n:ℝ) := by
  let s := Classical.choice (represented (sampleList (Draw2754.dist u.m u.t) n))
  rw [←average_eq u n s,s.lift (density u) (dens_nn u),funext (cov_now u)]
#print axioms cov_mean
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
