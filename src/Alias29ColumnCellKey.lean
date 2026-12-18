import Alias29ColumnChosenKey
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Alias29.Images.FieldTree.Sr Final Alias29.Contest
open scoped Classical
noncomputable section
set_option maxHeartbeats 540000
set_option maxRecDepth 7000
set_option exponentiation.threshold 10000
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
end Alias29.Shortage.Replay
