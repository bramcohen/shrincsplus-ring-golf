import Alias29ColumnDocket
import Alias29ColumnCellKey
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Alias29.Images.FieldTree.Sr Final Alias29.Contest
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 490000
set_option maxRecDepth 6000
set_option exponentiation.threshold 10000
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
end Alias29.Shortage.Replay
