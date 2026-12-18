import Alias29ColumnFactory
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Alias29.Images.FieldTree.Sr Final Alias29.Contest
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 7600
set_option exponentiation.threshold 10000
attribute [local irreducible] siteBook book tr htShape Tree.topLeaves
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)

theorem lowWord (p : VT) (n : ℕ) (eq : p.val.toNat = n) (le : n < Alt131.radix) :
    (Tree.topWord p).toNat = n := by
  rw [Tree.topWord,BitVec.extractLsb'_toNat,Nat.shiftRight_zero,eq,
    Nat.mod_eq_of_lt (le.trans (by decide +kernel : Alt131.radix < 2^128))]

theorem matching (z : Seed D) (v : Sites → Ans) :
    Realizes (factory sites roots cb) z v := by
  intro i y e
  change Top.choose ((prepared sites z.1).plan z.2) (vis v) = some (i,y) at e
  let h := table ((prepared sites z.1).left.install z.2 v)
  have eq := treeReplay sites z.1 z.2 v
  change (evalWithAnswerFn h (searchM (htCtx 3 0 (Tree.topLeaves z.1 h)) (htShape 3) 9)).map
      (Prod.map VT.val VT.val) =
      (Top.choose ((prepared sites z.1).plan z.2) (vis v)).map (restore v) at eq
  rw [e,Option.map_some] at eq
  cases result : evalWithAnswerFn h (searchM (htCtx 3 0 (Tree.topLeaves z.1 h)) (htShape 3) 9) with
  | none => rw [result] at eq; contradiction
  | some p =>
    rw [result,Option.map_some] at eq
    have ep : (p.1.val,p.2.val) = (val v i,rval y) := Option.some.inj eq
    refine ⟨Tree.Picked.mk ((Tree.topLeaves z.1 h).map Tree.fromNode) p,?_,?_,?_⟩
    · change evalWithAnswerFn h (Tree.root z.1) = _
      rw [Tree.evalRoot,result];rfl
    · apply lowWord p.1 _ _ (components _).1
      rw [show p.1.val = val v i from congrArg Prod.fst ep,
        Short2755.Primary.RootGame.Alias29.Column.num]
      rfl
    · exact lowWord p.2 _ ((congrArg BitVec.toNat (show p.2.val = rval y from congrArg Prod.snd ep)).trans
        (rval_nat y)) y.isLt

theorem chosenKey (z : Seed D) (v : Sites → Ans) (a : Ans)
    {i : Sites} {y : Top.Right} (e : pick (factory sites roots cb) z v = some (i,y)) :
    let q := number (decode (v i))
    let x := (search (factory sites roots cb)).patched z v a
    ∃ pk, (evalWithAnswerFn (table x) (candidate.run .keygen z.1)).output = some pk ∧
      pk.toNat = Alt131.residue q y.val + 5*(reduce a).val ∧
      Alt131.checkedJoin pk.toNat y.val (q/524288/5) = some q :=
  opening _ z v a (Tree.sharedPhysical z.1 (cb z.1)) (matching sites roots cb z v) e
#print axioms chosenKey
end
end Alias29.Shortage.Replay
