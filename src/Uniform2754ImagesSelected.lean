import Uniform2754ImagesTop
namespace Alias29.U2754.Images.Bank
open Alias29.Shortage Alias29.Shortage.Replay
open Alias29.Images Alias29.Images.FieldTree.Sr
open ShrincsGolf OracleComp OracleSpec
open Uniform2754.Calls.Hypertree (TopTable)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 600
attribute [local irreducible] tr htShape book Tree.topLeaves

def topOf (sk : SecretKey) (c : Context) : TopTable :=
  (fields (Tree.seed128 sk) (c,fun _ => 0)).2.1

theorem projects (sk : SecretKey) (c : Context) :
    topOf sk c = physicalRead (Final.table c) (Tree.topLeaves sk (Final.table c)) (tr 3) := by
  let v := (htCtx 3 0 (Tree.topLeaves sk (Final.table c))).lv
  let index (i : TopSites) := (below v (tr 3) 9 0 i).query
  have h (i : TopSites) : index i ∈ book :=
    included (q:=(below v (tr 3) 9 0 i).query) rfl
  have ve : v = (leaves book (Tree.seed128 sk) (c,fun _ => 0)).t := by
    unfold v Tree.topLeaves
    rfl
  let a (i : TopSites) := (⟨index i,h i⟩ : ↥book)
  have eq : topOf sk c = assign (tr 3) (fun i => c (a i)) := by
    unfold a index
    simp only [ve]
    rfl
  rw [eq]
  unfold physicalRead
  apply congrArg (assign _)
  funext i
  rw [← Final.on_table c _ (h i)]
  change Final.table c (below v (tr 3) 9 0 i).query = _
  rw [Site.wire (addressOK v i)]
  rfl

theorem chosen (sk : SecretKey) (c : Context) :
    solve (topOf sk c) = (evalWithAnswerFn (Final.table c) (Tree.root sk)).map
      (fun p => (p.pair.1.val,p.pair.2.val)) := by
  rw [projects,solve_eq,Tree.evalRoot,Option.map_map]
  rfl
#print axioms chosen
end
end Alias29.U2754.Images.Bank
