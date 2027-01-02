import Alias29ColumnPatchRule
import Alias29ColumnUntouched
import Alias29ColumnSaltClean
import Alias29ColumnChosenKey
import Alias29ColumnPol
import Alias29ColumnPool
import Alias29ColumnRetable
import Alias29ColumnSaltLoop
import Alias29ColumnLiveAgain
import Alias29ColumnLocalAvg
namespace Alias29.Shortage.Replay.Salted
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 640000
set_option maxRecDepth 7700
section
section
open ShrincsGolf OracleSpec OracleComp Alias29.Contest
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.External.Projection
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Final
open scoped Classical
attribute [local irreducible] siteBook book saltFrame msg
variable {D : Finset Query}
def weave (x : D → Ans) (g : Hash) : D → Ans := fun d => if (saltFrame d.val).isSome then g d.val else x d
theorem table_weave (x : D → Ans) (g : Hash) (q : Query) (e : saltFrame q = none) :
    table (weave x g) q = table x q := by
  unfold table extend
  split
  · simp only [weave,e,Option.isSome_none,Bool.false_eq_true,if_false]
  rfl
theorem install_weave {J : Type} (p : Placement D J) (x : D → Ans) (g : Hash)
    (fix : p.pick (weave x g) = p.pick x)
    (clean : ∀ i, saltFrame (p.pick x i).val = none) (v : J → Ans) :
    p.install (weave x g) v = weave (p.install x v) g := by
  funext d
  unfold Placement.install
  rw [fix]
  by_cases e : ∃ i, p.pick x i = d
  · have no := clean e.choose
    rw [e.choose_spec] at no
    simp only [weave,no,Option.isSome_none,Bool.false_eq_true,if_false,dif_pos e]
  · simp only [weave,dif_neg e]
#print axioms install_weave

end

open ShrincsGolf Alias29.Images OracleComp OracleSpec
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open Alias29.Images.FieldTree.Sr Final Alias29.Contest
open scoped Classical
attribute [local irreducible] siteBook book tr htShape Tree.topLeaves msg saltFrame
variable {D : Finset Query} (sites : siteBook ⊆ D) (sk : SecretKey) (x : D → Ans) (g : Hash)
theorem sameLayer : (layer D sk).leaves (weave x g) = (layer D sk).leaves x := by
  have e : Tree.topLeaves sk (table (weave x g)) = Tree.topLeaves sk (table x) :=
    Tree.topLeavesSalt sk (fun q h => table_weave x g q (plain h))
  exact congrArg (fun ys => (htCtx 3 0 ys).lv) e

theorem sameColumns :
    (prepared sites sk).left.pick (weave x g) = (prepared sites sk).left.pick x ∧
    (prepared sites sk).plan (weave x g) = (prepared sites sk).plan x := by
  let p := physical sites (layer D sk)
  have e : p.pick (weave x g) = p.pick x := congrArg (wireAddress sites) (sameLayer sk x g)
  apply (makeDet (tr 3) (htShape 3) profile rfl profile_ok p).2 x (weave x g) e
  unfold observe
  apply congrArg (assign _)
  funext j
  rw [e]
  have out : saltFrame (p.pick x j).val = none := plainSite (addressOK _ j)
  simp only [weave,out,Option.isSome_none,Bool.false_eq_true,if_false]

theorem weaveLeft (v : Sites → Ans) :
    (prepared sites sk).left.install (weave x g) v =
    weave ((prepared sites sk).left.install x v) g := by
  apply install_weave _ x g (sameColumns sites sk x g).1 _ v
  intro i
  obtain ⟨j,hj⟩ := (makeDet (tr 3) (htShape 3) profile rfl profile_ok (physical sites (layer D sk))).1 x i
  change (prepared sites sk).left.pick x i = (physical sites (layer D sk)).pick x j at hj
  rw [hj]
  exact plainSite (addressOK _ j)

theorem paired (v : Sites → Ans) :
    pair (Tree.publicTree sk) ((prepared sites sk).left.install (weave x g) v) =
    pair (Tree.publicTree sk) ((prepared sites sk).left.install x v) := by
  have a := treeReplay sites sk (weave x g) v
  have b := treeReplay sites sk x v
  dsimp only at a b
  rw [(sameColumns sites sk x g).2] at a
  have ab := a.trans b.symm
  unfold pair
  rw [Tree.evalTree,Tree.evalTree]
  let f := fun p : Node × Node => (p.1.extractLsb' 0 128,p.2.extractLsb' 0 128)
  have eq := congrArg (Option.map f) ab
  rw [Option.map_map,Option.map_map] at eq
  exact congrArg (fun u => u.getD (0,0)) eq
#print axioms paired
end

section
open ShrincsGolf Alias29.Images OracleComp OracleSpec
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Final Alias29.Contest
open scoped Classical
attribute [local irreducible] siteBook book tr FieldTree.Sr.htShape Tree.topLeaves msg saltFrame
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
attribute [local irreducible] Top.policy prepared
attribute [local irreducible] policyAt weave
theorem renewPolicy (sk : SecretKey) (x : D → Ans) (g : Hash) :
    policyAt sites roots cb (sk,weave x g) = policyAt sites roots cb (sk,x) := by
  rw [policy_eq,policy_eq]
  exact congrArg (fun p : Top.Plan Sites => Top.policy p) (sameColumns sites sk x g).2
#print axioms renewPolicy
end

section
open ShrincsGolf Alias29.Images OracleComp OracleSpec
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Final Alias29.Contest
open scoped Classical
attribute [local irreducible] siteBook book tr FieldTree.Sr.htShape Tree.topLeaves msg saltFrame
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
theorem renewRoot (tree : OracleComp HashSpec Pk.Top) (st : Stable tree D)
    (x : D → Ans) (g : Hash) (a : Ans)
    (pa : pair tree (weave x g) = pair tree x) :
    (placement tree roots st).install (weave x g) (fun _ => a) =
    weave ((placement tree roots st).install x (fun _ => a)) g := by
  apply install_weave (placement tree roots st) x g _ _ (fun _ => a)
  · apply Function.Embedding.ext
    intro u
    apply Subtype.ext
    change address tree (weave x g) = address tree x
    unfold address
    rw [pa,table_weave _ _ _ (plainMerge _),table_weave _ _ _ (plainRepeat _ 0 (Nat.zero_le 1))]
  · intro i
    exact plainRepeat _ 1 le_rfl
#print axioms renewRoot
end

open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
section
section
open Final Alias29.Contest
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
attribute [local irreducible] siteBook book tr FieldTree.Sr.htShape Tree.topLeaves msg saltFrame
attribute [local irreducible] prepared policyAt weave mergeH
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
attribute [local irreducible] factory Search.patched
theorem renewPatch (sk : SecretKey) (x : D → Ans) (g : Hash) (v : Sites → Ans) (a : Ans) :
    (search (factory sites roots cb)).patched (sk,weave x g) v a =
    weave ((search (factory sites roots cb)).patched (sk,x) v a) g := by
  have pa := paired sites sk x g v
  rw [weaveLeft sites sk x g v] at pa
  rw [patch_at,patch_at,rawPatch,rawPatch,weaveLeft sites sk x g v]
  exact renewRoot roots (Tree.publicTree sk) (Tree.stableTree D sk) _ _ a pa
#print axioms renewPatch
end

open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Final Alias29.Contest
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
attribute [local irreducible] siteBook book msg frame secretAt
variable {D : Finset Query}
def Contains (D : Finset Query) := ∀ sk m, secretAt sk m ∈ D
variable (ok : Contains D) (sk : SecretKey)
def index (m : Message) : D := ⟨secretAt sk m,ok sk m⟩
theorem validIndex : Function.Injective (index ok sk) := by
  intro m n e
  exact secretInj sk (congrArg Subtype.val e)

def fill (x : D → Ans) (t : Starts) := insertSalts (index ok sk) x t
theorem atIndex (x : D → Ans) (t : Starts) (m : Message) :
    start (fill ok sk x t (index ok sk m)) = t m :=
  reindexInside _ (validIndex ok sk) _ _ _ (allOf_nodup _) _ (mem_allOf _)
theorem away (x : D → Ans) (t : Starts) (j : D) (e : qLow j.val ≠ 2) :
    fill ok sk x t j = x j := by
  apply reindexOther
  intro m _ h
  subst j
  exact e (secretTag _ _)
theorem fill_eq (x : D → Ans) (t : Starts) :
    fill ok sk x t = weave x (table (fill ok sk x t)) := by
  funext j
  by_cases h : qLow j.val = 2
  · simp only [weave,saltFrame,h,ite_true,Option.isSome_some,table_at]
  simp only [weave,plain h,Option.isSome_none,Bool.false_eq_true,if_false]
  exact away ok sk x t j h
theorem fill_law {γ : Type} (f : (D → Ans) → ProbComp γ) :
    𝒮[tableDraw D >>= f] =
    𝒮[tableDraw D >>= fun x => startTable Message >>= fun t => f (fill ok sk x t)] := by
  letI : SampleableType (D → Ans) := tableSampler D
  exact insertLaw (index ok sk) f
#print axioms fill_law
#print axioms atIndex
end

open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Final Alias29.Contest
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
attribute [local irreducible] siteBook book msg frame secretAt policyAt weave fill
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
variable (ok : Contains D)
def refreshed (x : Snapshot D) (r : Starts) : Snapshot D := ((x.1.1,fill ok x.1.1 x.1.2 r),x.2)
theorem policyFill (sk : SecretKey) (x : D → Ans) (r : Starts) :
    policyAt sites roots cb (sk,fill ok sk x r) = policyAt sites roots cb (sk,x) := by
  rw [fill_eq]
  exact renewPolicy sites roots cb sk x _
theorem fillPool {γ : Type} (f : Snapshot D → ProbComp γ) :
    𝒮[poolKeys sites roots cb >>= f] =
    𝒮[poolKeys sites roots cb >>= fun x => startTable Message >>= fun r => f (refreshed ok x r)] := by
  simp only [poolKeys,original,bind_assoc,pure_bind]
  apply evalSPMF_bind_congr'
  intro sk
  rw [fill_law ok sk]
  apply evalSPMF_bind_congr'
  intro x
  simp only [policyFill]
  rw [swap2]
  apply evalSPMF_bind_congr'
  intro c
  exact swap2 (startTable Message) _ (fun r o => f ((sk,fill ok sk x r),c,o))
theorem fill_EV (f : Snapshot D → ℝ≥0∞) :
    expectedValue (poolKeys sites roots cb) f =
      expectedValue (poolKeys sites roots cb) (fun x =>
        expectedValue (startTable Message) (fun r => f (refreshed ok x r))) := by
  have e := sameEV (fillPool sites roots cb ok (fun x => (pure x : ProbComp (Snapshot D)))) f
  simpa only [expectedValue_bind,expectedValue_pure,bind_pure] using e
#print axioms fill_EV
end
end Alias29.Shortage.Replay.Salted
