import Uniform2754FinalEvent
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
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
variable (a : SetData) (t : Carry)
variable (g : (c : Place → ℕ) → Body c → ℚ) (hg : ∀ c H, 0 ≤ g c H)
local notation "B" => batch (visit a)
include hg in
theorem batch_nn (n : ℕ) (c : Place → ℕ) (H : Body c) : 0 ≤ (B) g n c H := by
  induction n generalizing c with
  | zero => exact hg _ _
  | succ n ih =>
    rw [batch,visit,Law.ev]
    exact sum_nonneg fun j _ => mul_nonneg ((law a).pos _) (umean_nonneg (fun x => ih _ _))

include hg in
theorem collect_law (n : ℕ) (c : Place → ℕ) (H : Body c) :
    expectedValue (sampleList (dist a t) n) (fun xs => ENNReal.ofReal (collect g xs c H:ℝ)) =
      ENNReal.ofReal ((B) g n c H:ℝ) := by
  induction n generalizing c with
  | zero => simp only [sampleList,expectedValue_pure,collect,batch]
  | succ n ih =>
    simp only [sampleList,expectedValue_bind,expectedValue_pure,collect,batch]
    simp_rw [ih]
    exact law_draw a t (fun j x => (B) g n (tick c j) (insertAt c j H x))
      (fun _ _ => batch_nn a g hg _ _ _)


theorem conditioned (g : (c : Place → ℕ) → Body c → ℚ) (n : ℕ) :
    batch (visit a) g n (fun _ => 0) default =
    roll (law a) (fun u => umean (Body u) (g u)) n (fun _ => 0) := by
  have eq (f : Place → Ticket → ℚ) :
      visit a f = 1*(law a).ev (fun j => umean Ticket (f j)) := (one_mul _).symm
  simpa only [one_pow,one_mul] using batchStart _ _ _ eq g n
variable (u : Input)
def game : Game Answer := ⟨pass a u.t,dist a u.t,u.oth,event,event_mono,u.other⟩
def density (xs : List Answer) := (law a).ev fun j => atPlace j xs
theorem dens_nn (xs : List Answer) : 0 ≤ density a xs :=
  sum_nonneg fun j _ => mul_nonneg ((law a).pos _) (umean_nonneg fun _ => ite_nonneg zero_le_one le_rfl)

theorem cov_now (xs : List Answer) :
    cov (config (game a u)) event xs = ENNReal.ofReal (density a xs:ℝ) := by
  let f := fun j x => if Event.onSet (Census.tier j) (gathered xs j) x then (1:ℚ) else 0
  have hf (j x) : 0 ≤ f j x := by unfold f;split <;> norm_num
  have h := law_draw a u.t f hf
  rw [visit] at h
  refine Eq.trans ?_ h
  unfold cov
  apply congrArg (expectedValue (dist a u.t))
  funext x
  by_cases v : event xs x
  · rw [ind_of v]; unfold event at v
    simp only [f,if_pos v,Rat.cast_one,ENNReal.ofReal_one]
  · rw [ind_of_not v]; unfold event at v
    simp only [f,if_neg v,Rat.cast_zero,ENNReal.ofReal_zero]

theorem marginal_mean (j : Place) (n : ℕ) :
    batch (visit a) (marginal j) n (fun _ => 0) default =
      Distinct.single ((law a).wt j) (full (Census.tier j)) n 0 := by
  rw [conditioned]
  have d (c : Place → ℕ) : umean (Body c) (marginal j c) = full (Census.tier j) (c j) :=
    FitsCert.one (fun i => Bucket (c i)) j (share (Census.tier j))
  simp only [d]
  exact Distinct.first (law a) j (full (Census.tier j)) n (fun _ => 0)

theorem average_eq (n : ℕ) (s : Sample (sampleList (dist a t) n)) :
    s.law.ev (fun i => density a (s.out i)) = mean a n := by
  have e (j : Place) : s.law.ev (fun i => atPlace j (s.out i)) =
      Distinct.single ((law a).wt j) (full (Census.tier j)) n 0 := by
    have hn (c H) : 0 ≤ marginal j c H := share_nn _ _
    have r := collect_law a t (marginal j) hn n (fun _ => 0) default
    simp only [marginal_eq] at r
    have positive (xs) : 0 ≤ atPlace j xs :=
      umean_nonneg fun _ => ite_nonneg zero_le_one le_rfl
    have b := (s.lift (atPlace j) positive).trans r
    exact (Rat.cast_injective (α:=ℝ) ((ENNReal.ofReal_eq_ofReal_iff
      (Rat.cast_nonneg.mpr (sum_nonneg fun i _ => mul_nonneg (s.law.pos i) (positive _)))
      (Rat.cast_nonneg.mpr (batch_nn a _ hn _ _ _))).mp b)).trans (marginal_mean a j n)
  unfold mean density
  simp only [Law.ev,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←e j,Law.ev,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

include t in
theorem avg_nn (n : ℕ) : 0 ≤ mean a n := by
  let s := Classical.choice (represented (sampleList (dist a t) n))
  rw [←average_eq a t n s]
  exact sum_nonneg fun i _ => mul_nonneg (s.law.pos i) (dens_nn _ _)

theorem cov_mean (n : ℕ) :
    expectedValue (sampleList (dist a u.t) n) (cov (config (game a u)) event) =
      ENNReal.ofReal (mean a n:ℝ) := by
  let s := Classical.choice (represented (sampleList (dist a u.t) n))
  rw [←average_eq a u.t n s,s.lift (density a) (dens_nn a),funext (cov_now a u)]
#print axioms cov_mean
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
