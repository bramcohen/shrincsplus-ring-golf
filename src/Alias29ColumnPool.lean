import Alias29ColumnDocket
import Alias29ColumnChosenKey
import ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase
namespace Alias29.Shortage.Replay
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 600000
set_option maxRecDepth 7200
section
section
open ShrincsGolf Alias29.Images OracleComp OracleSpec
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Alias29.Images.FieldTree.Sr Final Alias29.Contest
open scoped Classical
attribute [local irreducible] siteBook book tr htShape Tree.topLeaves factory
local instance : NeZero cols := ⟨by decide +kernel⟩
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
abbrev col (s : Fin 5) (u : Nat) (y : Top.Right) := u*5 + Alt131.Bucket.rem5 s.val y.val
theorem remCol (s : Fin 5) (u : Nat) (y : Top.Right) :
    (col s u y + y.val/524288)%5 = s.val ∧ col s u y / 5 = u := by
  unfold col Alt131.Bucket.rem5
  omega
def policyAt (z : Seed D) := Top.policy ((search (factory sites roots cb)).plan z)
def rotated (w : Table Sites) (i : Sites) (k : Fin cols) := rotate (k - (w i).2) w

theorem cellKey (z : Seed D) (w : Table Sites) (i : Sites) (y : Top.Right)
    (chosen : (policyAt sites roots cb z).choose (view w) = some (i,y))
    (s : Fin 5) (u : Nat) (ok : col s u y < cols) (v : Sites → Ans)
    (inRow : map decode v = rotated w i ⟨col s u y,ok⟩) (a : Ans) :
    let x := (search (factory sites roots cb)).patched z v a
    ∃ pk, (evalWithAnswerFn (table x) (candidate.run .keygen z.1)).output = some pk ∧
      pk.toNat = s.val + 5*(reduce a).val ∧
      Alt131.checkedJoin pk.toNat y.val u = some (number (decode (v i))) := by
  intro x
  let k : Fin cols := ⟨col s u y,ok⟩
  have h := decoded _ _ _ _ chosen k a
  have e : pick (factory sites roots cb) z v = some (i,y) := by
    change (policyAt sites roots cb z).choose (view (map decode v)) = _
    rw [inRow]
    exact h.1
  obtain ⟨pk,output,key,opening⟩ := chosenKey sites roots cb z v a e
  have t : number (decode (v i))/524288 = col s u y := by
    change number (map decode v i)/524288 = _
    rw [inRow]
    exact h.2.1
  rw [t,(remCol s u y).2] at opening
  refine ⟨pk,output,?_,opening⟩
  rw [key,Alt131.residue,t,(remCol s u y).1]
#print axioms cellKey
end

open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Alias29.Images.FieldTree.Sr Final Alias29.Contest
open scoped ENNReal Classical
local instance : NeZero cols := ⟨by decide +kernel⟩
def drawCell (p : Policy Sites) (c : Cell) : ProbComp (Option Entry) :=
  match p.choose (view c.1) with
  | none => pure none
  | some (i,y) =>
    if h : col c.2.2 c.2.1.val y < cols then rowDraw (rotated c.1 i ⟨_,h⟩)
    else pure none

theorem draw_eq (p : Policy Sites) (c : Cell) (f : (Sites → Ans) → Ans → ℚ) (nn : ∀ v a, 0 ≤ f v a) :
    expectedValue (drawCell p c) (rawFee f) = ENNReal.ofReal (projected p f c.1 c.2.1.val c.2.2:ℝ) := by
  unfold drawCell projected cell
  cases e : p.choose (view c.1) with
  | none => simp [expectedValue_pure,rawFee]
  | some k =>
    obtain ⟨i,y⟩ := k
    dsimp only
    by_cases ok : col c.2.2 c.2.1.val y < cols
    · simp only [dif_pos ok]
      exact row_pay f nn _
    · simp only [dif_neg ok,expectedValue_pure,rawFee,Rat.cast_zero,ENNReal.ofReal_zero]

variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
theorem draw_live (z : Seed D) (c : Cell) (v : Sites → Ans) (a : Ans)
    (hy : some (v,a) ∈ support (drawCell (policyAt sites roots cb z) c)) :
    let x := (search (factory sites roots cb)).patched z v a
    ∃ pk i y, (evalWithAnswerFn (table x) (candidate.run .keygen z.1)).output = some pk ∧
      pk.toNat = c.2.2.val + 5*(reduce a).val ∧
      pick (factory sites roots cb) z v = some (i,y) ∧
      Alt131.checkedJoin pk.toNat y.val c.2.1.val = some (number (decode (v i))) := by
  unfold drawCell at hy
  cases e : (policyAt sites roots cb z).choose (view c.1) with
  | none => simp [e] at hy
  | some k =>
    obtain ⟨i,y⟩ := k
    rw [e] at hy
    dsimp only at hy
    split at hy
    next ok =>
      have row := row_live _ _ _ hy
      obtain ⟨pk,output,pkEq,openEq⟩ := cellKey sites roots cb z c.1 i y e c.2.2 c.2.1.val ok v row a
      refine ⟨pk,i,y,output,pkEq,?_,openEq⟩
      change (policyAt sites roots cb z).choose (view (map decode v)) = _
      rw [row,rotated,stable,e]
    · simp at hy
#print axioms draw_live
#print axioms draw_eq
end

open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Alias29.Images.FieldTree.Sr Final Alias29.Contest
open scoped ENNReal Classical
abbrev Snapshot (D : Finset Query) := Seed D × Cell × Option Entry
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
def poolKeys : ProbComp (Snapshot D) :=
  original D >>= fun z => sampleCell >>= fun c => drawCell (policyAt sites roots cb z) c >>= fun o => pure (z,c,o)
def seedOf (x : Snapshot D) : ProbComp (Seed D) := pure x.1
theorem prior : 𝒮[poolKeys sites roots cb >>= seedOf] = 𝒮[original D] := by
  simp only [poolKeys,seedOf,bind_assoc,pure_bind]
  conv_rhs => rw [←bind_pure (original D)]
  apply evalSPMF_bind_congr'
  intro z
  refine Eq.trans (b := 𝒮[sampleCell >>= fun _ => pure z]) ?_ ?_
  · apply evalSPMF_bind_congr'
    intro c
    exact R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _
  · exact R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _

def due (reward : Pay D) (x : Snapshot D) := rawFee (reward x.1) x.2.2
theorem balance (reward : Pay D) (nn : ∀ i z v, 0 ≤ reward i z v) :
    expectedValue (poolKeys sites roots cb) (Experiment.actual seedOf (search (factory sites roots cb)).plan reward) =
      expectedValue (poolKeys sites roots cb) (due reward) := by
  simp only [poolKeys,Experiment.actual,seedOf,due,expectedValue_bind,expectedValue_pure]
  apply congrArg (expectedValue (original D))
  funext z
  have ev {A : Type} (p : ProbComp A) (t : ℝ≥0∞) : expectedValue p (fun _ => t) = t :=
    expectedValue_const (by simp) _
  simp only [ev]
  apply congrArg (expectedValue sampleCell)
  funext c
  exact (draw_eq (policyAt sites roots cb z) c (reward z) (nn z)).symm
#print axioms prior
#print axioms balance
end
end Alias29.Shortage.Replay
