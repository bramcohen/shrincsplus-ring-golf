import Uniform2754FinalPSetEvent
import Uniform2754FinalOmit
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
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
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct

def atPlace (P : _root_.Alias29.U2754.DigestP.Point) (j : Place) (xs : List Answer) :=
  volume (Census.tier j) (gathered P xs j)
theorem marginal_eq (P : _root_.Alias29.U2754.DigestP.Point) (j : Place) (xs : List Answer) :
    Draw2754P.collect P (marginal j) xs (fun _ => 0) default = atPlace P j xs := by
  unfold marginal
  simp only [share_eq]
  exact collect_start P j (fun S => volume (Census.tier j) S) xs

variable (P : _root_.Alias29.U2754.DigestP.Point) (a : SetData)
  (t : _root_.Alias29.U2754.DigestP.Carry P)
variable (g : (c : Place → ℕ) → Body c → ℚ) (hg : ∀ c H, 0 ≤ g c H)
local notation "B" => batch (visit a)

include hg in
theorem collect_law (n : ℕ) (c : Place → ℕ) (H : Body c) :
    expectedValue (sampleList (dist P a t) n)
      (fun xs => ENNReal.ofReal (Draw2754P.collect P g xs c H:ℝ)) =
      ENNReal.ofReal ((B) g n c H:ℝ) := by
  induction n generalizing c with
  | zero => simp only [sampleList,expectedValue_pure,Draw2754P.collect,batch]
  | succ n ih =>
    simp only [sampleList,expectedValue_bind,expectedValue_pure,Draw2754P.collect,batch]
    simp_rw [ih]
    exact law_draw P a t (fun j x => (B) g n (tick c j) (insertAt c j H x))
      (fun _ _ => Wide.Scan2754.batch_nn a g hg _ _ _)

variable (u : Input P)
def game : Game Answer := ⟨pass P a u.t,dist P a u.t,u.oth,event P,event_mono P,u.other⟩
def density (xs : List Answer) := (law a).ev fun j => atPlace P j xs
theorem dens_nn (xs : List Answer) : 0 ≤ density P a xs :=
  sum_nonneg fun j _ => mul_nonneg ((law a).pos _) (umean_nonneg fun _ => ite_nonneg zero_le_one le_rfl)

theorem cov_now (xs : List Answer) :
    cov (config (game P a u)) (event P) xs = ENNReal.ofReal (density P a xs:ℝ) := by
  let f := fun j x => if Event.onSet (Census.tier j) (gathered P xs j) x then (1:ℚ) else 0
  have hf (j x) : 0 ≤ f j x := by unfold f;split <;> norm_num
  have h := law_draw P a u.t f hf
  rw [visit] at h
  refine Eq.trans ?_ h
  unfold cov
  apply congrArg (expectedValue (dist P a u.t))
  funext x
  by_cases v : event P xs x
  · rw [ind_of v]; unfold event at v
    simp only [f,if_pos v,Rat.cast_one,ENNReal.ofReal_one]
  · rw [ind_of_not v]; unfold event at v
    simp only [f,if_neg v,Rat.cast_zero,ENNReal.ofReal_zero]

theorem average_eq (n : ℕ) (s : Sample (sampleList (dist P a t) n)) :
    s.law.ev (fun i => density P a (s.out i)) = mean a n := by
  have e (j : Place) : s.law.ev (fun i => atPlace P j (s.out i)) =
      Distinct.single ((law a).wt j) (full (Census.tier j)) n 0 := by
    have hn (c H) : 0 ≤ marginal j c H := share_nn _ _
    have r := collect_law P a t (marginal j) hn n (fun _ => 0) default
    simp only [marginal_eq] at r
    have positive (xs) : 0 ≤ atPlace P j xs :=
      umean_nonneg fun _ => ite_nonneg zero_le_one le_rfl
    have b := (s.lift (atPlace P j) positive).trans r
    exact (Rat.cast_injective (α:=ℝ) ((ENNReal.ofReal_eq_ofReal_iff
      (Rat.cast_nonneg.mpr (sum_nonneg fun i _ => mul_nonneg (s.law.pos i) (positive _)))
      (Rat.cast_nonneg.mpr (Wide.Scan2754.batch_nn a _ hn _ _ _))).mp b)).trans
        (Wide.Scan2754.marginal_mean a j n)
  unfold mean density
  simp only [Law.ev,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←e j,Law.ev,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

include t in
theorem avg_nn (n : ℕ) : 0 ≤ mean a n := by
  let s := Classical.choice (represented (sampleList (dist P a t) n))
  rw [←average_eq P a t n s]
  exact sum_nonneg fun i _ => mul_nonneg (s.law.pos i) (dens_nn _ _ _)

theorem cov_mean (n : ℕ) :
    expectedValue (sampleList (dist P a u.t) n) (cov (config (game P a u)) (event P)) =
      ENNReal.ofReal (mean a n:ℝ) := by
  let s := Classical.choice (represented (sampleList (dist P a u.t) n))
  rw [←average_eq P a u.t n s,s.lift (density P a) (dens_nn P a),funext (cov_now P a u)]
#print axioms cov_mean
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
