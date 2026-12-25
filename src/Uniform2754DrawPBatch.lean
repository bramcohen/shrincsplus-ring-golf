import Uniform2754DrawPLaw
namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.U2754.DigestP ShrincsGolfCandidate.CodeW
variable (P : Point) (m : Mask (Fin 512)) (t : Carry P)
open Batch Distinct
def collect (P : Point) (g : (c : Place → ℕ) → Body c → ℚ) :
    List Answer → (c : Place → ℕ) → Body c → ℚ
  | [],c,H => g c H
  | x::xs,c,H => collect P g xs (tick c (read P x).1) (insertAt c (read P x).1 H (read P x).2)

theorem collect_nn (g : (c : Place → ℕ) → Body c → ℚ) (h : ∀ c H, 0 ≤ g c H)
    (xs : List Answer) (c : Place → ℕ) (H : Body c) : 0 ≤ collect P g xs c H := by
  induction xs generalizing c with
  | nil => exact h c H
  | cons _ _ ih => exact ih _ _

theorem draw_eq (f : Place → Ticket → ℚ) :
    conditionalDraw P m t f = m.law.ev (fun j => umean Ticket (f j)) := by
  rw [conditionalDraw,exactDraw,mul_div_cancel_left₀ _ (pos P m).ne']

variable (g : (c : Place → ℕ) → Body c → ℚ) (hg : ∀ c H, 0 ≤ g c H)
local notation "B" => batch (conditionalDraw P m t)
include hg in
theorem batch_nn (n : ℕ) (c : Place → ℕ) (H : Body c) : 0 ≤ (B) g n c H := by
  induction n generalizing c with
  | zero => exact hg _ _
  | succ n ih =>
    rw [batch,draw_eq,Law.ev]
    exact sum_nonneg fun j _ => mul_nonneg (m.law.pos _) (umean_nonneg (fun x => ih _ _))

include hg in
theorem collect_law (n : ℕ) (c : Place → ℕ) (H : Body c) :
    expectedValue (sampleList (dist P m t) n) (fun xs => ENNReal.ofReal (collect P g xs c H:ℝ)) =
      ENNReal.ofReal ((B) g n c H:ℝ) := by
  induction n generalizing c with
  | zero => simp only [sampleList,expectedValue_pure,collect,batch]
  | succ n ih =>
    simp only [sampleList,expectedValue_bind,expectedValue_pure,collect,batch]
    simp_rw [ih]
    exact law_draw P m t (fun j x => (B) g n (tick c j) (insertAt c j H x))
      (fun _ _ => batch_nn P m t g hg _ _ _)

variable {Msg : Type} [DecidableEq Msg] (oth : ProbComp Bool)
    (adv : Adv Salt Msg Answer) (q l r : ℕ)
local notation "R" => tapeSample (2^26) (pass P m t) (dist P m t) oth adv q l r
def observed (i : (R).I) := collect P g (((R).out i).1 ++ ((R).out i).2.1) (fun _ => 0) default
include hg in
theorem collected [Fintype Msg] :
    (R).law.ev (observed P m t g oth adv q l r) = (B) g (l+r) (fun _ => 0) default := by
  have eq := blindTapeLaw (2^26) (pass P m t) (dist P m t) oth adv q l r
    (fun ds => collect P g ds (fun _ => 0) default) (fun _ => collect_nn P g hg _ _ _)
  have eq' := collect_law P m t g hg (l+r) (fun _ => 0) default
  rw [ev_congr_S (sampleList_append (dist P m t) l r).symm] at eq'
  simp only [expectedValue_bind,expectedValue_pure] at eq'
  have hp : 0 ≤ (R).law.ev (observed P m t g oth adv q l r) :=
    sum_nonneg fun i _ => mul_nonneg ((R).law.pos _) (collect_nn P g hg _ _ _)
  exact Rat.cast_injective (α:=ℝ) ((ENNReal.ofReal_eq_ofReal_iff
    (Rat.cast_nonneg.mpr hp) (Rat.cast_nonneg.mpr (batch_nn P m t g hg _ _ _))).mp (eq.trans eq'))

theorem collect_apply {A : Type} (f : (A → ℚ) → ℚ)
    (u : (c : Place → ℕ) → Body c → A → ℚ) (xs : List Answer) (c : Place → ℕ) (H : Body c) :
    collect P (fun y h => f (fun j => u y h j)) xs c H =
      f (fun j => collect P (fun y h => u y h j) xs c H) := by
  induction xs generalizing c with
  | nil => rfl
  | cons _ _ ih => simp only [collect]; exact ih _ _
theorem collect_sub (a b : (c : Place → ℕ) → Body c → ℚ)
    (xs : List Answer) (c : Place → ℕ) (H : Body c) :
    collect P (fun y h => a y h - b y h) xs c H = collect P a xs c H - collect P b xs c H := by
  induction xs generalizing c with
  | nil => rfl
  | cons _ _ ih => simp only [collect]; exact ih _ _

theorem batch_sub (a b : (c : Place → ℕ) → Body c → ℚ)
    (n : ℕ) (c : Place → ℕ) (H : Body c) :
    (B) (fun y h => a y h - b y h) n c H = (B) a n c H - (B) b n c H := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [batch,draw_eq,ih,umean,sum_sub_distrib,sub_div,RootGame.sub]

theorem all_collected [Fintype Msg] :
    (R).law.ev (observed P m t g oth adv q l r) = (B) g (l+r) (fun _ => 0) default := by
  let a := fun c H => max (g c H) 0
  let b := fun c H => max (-g c H) 0
  have e : g = fun c H => a c H - b c H := by
    funext c H
    simp only [a,b,max_def]
    split <;> split <;> linarith
  rw [e,batch_sub,←collected P m t a (fun _ _ => le_max_right _ _) oth adv q l r,
    ←collected P m t b (fun _ _ => le_max_right _ _) oth adv q l r,←RootGame.sub]
  apply congrArg (R).law.ev
  funext i
  exact collect_sub P a b _ _ _
#print axioms all_collected
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
