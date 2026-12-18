import Uniform2754FinalStrong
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

variable (m : Mask (Fin 512)) (t : Carry)
variable (g : (c : Place → ℕ) → Body c → ℚ) (hg : ∀ c H, 0 ≤ g c H)
local notation "B" => batch (Draw2754.conditionalDraw m t)
variable {Msg : Type} [DecidableEq Msg] (oth : ProbComp Bool)
    (adv : Adv Salt Msg Answer) (q l r : ℕ)
local notation "R" => tapeSample (2^26) (Draw2754.pass m t) (Draw2754.dist m t) oth adv q l r
def observed (i : (R).I) := Wide.Scan2754.collect g (((R).out i).1 ++ ((R).out i).2.1) (fun _ => 0) default
include hg in
theorem collected [Fintype Msg] :
    (R).law.ev (observed m t g oth adv q l r) = (B) g (l+r) (fun _ => 0) default := by
  have eq := blindTapeLaw (2^26) (Draw2754.pass m t) (Draw2754.dist m t) oth adv q l r
    (fun ds => Wide.Scan2754.collect g ds (fun _ => 0) default) (fun _ => Wide.Scan2754.collect_nn g hg _ _ _)
  have eq' := collect_law m t g hg (l+r) (fun _ => 0) default
  rw [ev_congr_S (sampleList_append (Draw2754.dist m t) l r).symm] at eq'
  simp only [expectedValue_bind,expectedValue_pure] at eq'
  have hp : 0 ≤ (R).law.ev (observed m t g oth adv q l r) :=
    sum_nonneg fun i _ => mul_nonneg ((R).law.pos _) (Wide.Scan2754.collect_nn g hg _ _ _)
  exact Rat.cast_injective (α:=ℝ) ((ENNReal.ofReal_eq_ofReal_iff
    (Rat.cast_nonneg.mpr hp) (Rat.cast_nonneg.mpr (batch_nn m t g hg _ _ _))).mp (eq.trans eq'))

theorem collect_apply {A : Type} (f : (A → ℚ) → ℚ)
    (u : (c : Place → ℕ) → Body c → A → ℚ) (xs : List Answer) (c : Place → ℕ) (H : Body c) :
    Wide.Scan2754.collect (fun y h => f (fun j => u y h j)) xs c H =
      f (fun j => Wide.Scan2754.collect (fun y h => u y h j) xs c H) := by
  induction xs generalizing c with
  | nil => rfl
  | cons _ _ ih => simp only [Wide.Scan2754.collect]; exact ih _ _
theorem collect_sub (a b : (c : Place → ℕ) → Body c → ℚ)
    (xs : List Answer) (c : Place → ℕ) (H : Body c) :
    Wide.Scan2754.collect (fun y h => a y h - b y h) xs c H = Wide.Scan2754.collect a xs c H - Wide.Scan2754.collect b xs c H := by
  induction xs generalizing c with
  | nil => rfl
  | cons _ _ ih => simp only [Wide.Scan2754.collect]; exact ih _ _

theorem batch_sub (a b : (c : Place → ℕ) → Body c → ℚ)
    (n : ℕ) (c : Place → ℕ) (H : Body c) :
    (B) (fun y h => a y h - b y h) n c H = (B) a n c H - (B) b n c H := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [batch,draw_eq,ih,umean,sum_sub_distrib,sub_div,RootGame.sub]

theorem all_collected [Fintype Msg] :
    (R).law.ev (observed m t g oth adv q l r) = (B) g (l+r) (fun _ => 0) default := by
  let a := fun c H => max (g c H) 0
  let b := fun c H => max (-g c H) 0
  have e : g = fun c H => a c H - b c H := by
    funext c H
    simp only [a,b,max_def]
    split <;> split <;> linarith
  rw [e,batch_sub,←collected m t a (fun _ _ => le_max_right _ _) oth adv q l r,
    ←collected m t b (fun _ _ => le_max_right _ _) oth adv q l r,←RootGame.sub]
  apply congrArg (R).law.ev
  funext i
  exact collect_sub a b _ _ _
#print axioms all_collected
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
