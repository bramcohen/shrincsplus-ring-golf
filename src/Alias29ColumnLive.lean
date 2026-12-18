import Alias29ColumnStakes
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Alias29.Images.FieldTree.Sr Final Alias29.Contest
open scoped Classical
noncomputable section
set_option maxHeartbeats 130000
set_option maxRecDepth 1400
set_option exponentiation.threshold 10000
attribute [local irreducible] siteBook book tr htShape Tree.topLeaves
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)

open Short2755.Primary.RootGame.Alias29.External.Projection
attribute [local irreducible] Tree.root table
theorem pickedTree (z : Seed D) (v : Sites → Ans) (a : Ans)
    {i : Sites} {y : Top.Right} (e : pick (factory sites roots cb) z v = some (i,y)) :
    let x := (search (factory sites roots cb)).patched z v a
    ∃ t, evalWithAnswerFn (table x) (Tree.root z.1) = some t := by
  obtain ⟨t,good,_,_⟩ := matching sites roots cb z v i y e
  exact ⟨t,(unchanged roots ((factory sites roots cb).fresh z.1)
    (leftTable (factory sites roots cb) z v) a).trans good⟩

def Facts (sk : SecretKey) (H : Hash) (c : Cell) (a : Ans) :=
  (∃ t, evalWithAnswerFn H (Tree.root sk) = some t) ∧
    ∃ pk : PublicKey, evalWithAnswerFn H (machinePrograms candidate .keygen sk) = some pk ∧
      pk.toNat = c.2.2.val + 5*(reduce a).val

theorem key_run (H : Hash) (sk : SecretKey) : evalWithAnswerFn H (machinePrograms candidate .keygen sk) =
    (evalWithAnswerFn H (candidate.run .keygen sk)).output := by
  unfold machinePrograms
  rw [evalWithAnswerFn_map]
theorem facts (z : Seed D) (c : Cell) (v : Sites → Ans) (a : Ans)
    (hy : some (v,a) ∈ support (drawCell (policyAt sites roots cb z) c)) :
    let x := (search (factory sites roots cb)).patched z v a
    Facts z.1 (table x) c a := by
  intro x
  obtain ⟨pk,i,y,k,key,selected,_⟩ := draw_live sites roots cb z c v a hy
  refine ⟨pickedTree sites roots cb z v a selected,pk,?_,key⟩
  exact (key_run (table x) z.1).trans k
#print axioms facts
end
end Alias29.Shortage.Replay
