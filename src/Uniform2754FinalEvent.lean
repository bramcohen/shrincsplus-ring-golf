import Uniform2754FinalWitness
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
def collect (g : (c : Place → ℕ) → Body c → ℚ) :
    List Answer → (c : Place → ℕ) → Body c → ℚ
  | [],c,H => g c H
  | x::xs,c,H => collect g xs (tick c (Draw2754.read x).1) (insertAt c (Draw2754.read x).1 H (Draw2754.read x).2)

theorem collect_nn (g : (c : Place → ℕ) → Body c → ℚ) (h : ∀ c H, 0 ≤ g c H)
    (xs : List Answer) (c : Place → ℕ) (H : Body c) : 0 ≤ collect g xs c H := by
  induction xs generalizing c with
  | nil => exact h c H
  | cons _ _ ih => exact ih _ _

def gathered (xs : List Answer) (j : Place) : Set Ticket := {b | ∃ x ∈ xs, Draw2754.read x = (j,b)}
theorem collect_set (j : Place) (f : Set Ticket → ℚ) (xs : List Answer)
    (c : Place → ℕ) (H : Body c) :
    collect (fun _ h => f (members (h j))) xs c H = f (members (H j) ∪ gathered xs j) := by
  induction xs generalizing c with
  | nil => simp [collect,gathered]
  | cons x xs ih =>
    rw [collect,ih,member_insert]
    apply congrArg f
    ext y
    simp only [Set.mem_union,gathered,Set.mem_ofPred_eq,List.mem_cons,Prod.ext_iff]
    split <;> grind
theorem collect_start (j : Place) (f : Set Ticket → ℚ) (xs : List Answer) :
    collect (fun _ h => f (members (h j))) xs (fun _ => 0) default = f (gathered xs j) := by
  rw [collect_set]
  have e : ∀ b : Bucket 0, members b = ∅ := by intro b;ext x;simp [members]
  rw [e,Set.empty_union]
def event (xs : List Answer) (y : Answer) :=
  Event.onSet (Census.tier (Draw2754.read y).1) (gathered xs (Draw2754.read y).1) (Draw2754.read y).2
theorem event_mono (xs ys : List Answer) (y : Answer) (h : ∀ x ∈ xs, x ∈ ys)
    (a : event xs y) : event ys y := by
  apply Event.set_mono _ _ _ a
  exact fun z ⟨t,m,e⟩ => ⟨t,h t m,e⟩

def atPlace (j : Place) (xs : List Answer) := volume (Census.tier j) (gathered xs j)
theorem marginal_eq (j : Place) (xs : List Answer) :
    collect (marginal j) xs (fun _ => 0) default = atPlace j xs := by
  unfold marginal
  simp only [share_eq]
  exact collect_start _ _ _


structure Input where
  t : Carry
  oth : ProbComp Bool
  other : expectedValue oth (fun b => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (b = true)) ≤
    ENNReal.ofReal (Alt131.c:ℝ)
variable (a : SetData) (t : Carry)
theorem exists_live : Nonempty (live a t) := by
  by_contra h
  have z (d : Answer) : ¬good a t d = true :=
    fun e => h ⟨⟨d,mem_filter.mpr ⟨mem_univ _,e⟩⟩⟩
  have u := freq_pos a
  rw [←freq_eq a t] at u
  simp [z,umean] at u

def pass := good a t <$> Counter92.uniform Answer
def dist : ProbComp Answer :=
  letI := exists_live a t
  Subtype.val <$> Counter92.uniform (live a t)

theorem law_draw (f : Place → Ticket → ℚ) (hf : ∀ j x, 0 ≤ f j x) :
    expectedValue (dist a t) (fun d => ENNReal.ofReal (f (Draw2754.read d).1 (Draw2754.read d).2 : ℝ)) =
      ENNReal.ofReal (visit a f : ℝ) := by
  let := exists_live a t
  rw [dist,expectedValue_map,uniformMean
    (fun x : live a t => f (Draw2754.read x.val).1 (Draw2754.read x.val).2) (fun _ => hf _ _)]
  rw [live,filterMean (fun d => good a t d = true) (fun d => f (Draw2754.read d).1 (Draw2754.read d).2),
    draw,freq_eq,mul_div_cancel_left₀ _ (freq_pos a).ne']
theorem pass_prob : chance (pass a t) (· = true) = freq a := by
  obtain ⟨l,_,e⟩ := chance_ok (pass a t) (· = true)
  apply Rat.cast_injective (α:=ℝ)
  apply (ENNReal.ofReal_eq_ofReal_iff (Rat.cast_nonneg.mpr l) (Rat.cast_nonneg.mpr (freq_pos a).le)).mp
  rw [e,pass,expectedValue_map,←freq_eq a t,←uniformMean _ (fun _ => by split <;> norm_num)]
  apply congrArg (expectedValue _)
  funext x
  cases e : good a t x <;> simp [ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind]
#print axioms law_draw
#print axioms pass_prob
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
