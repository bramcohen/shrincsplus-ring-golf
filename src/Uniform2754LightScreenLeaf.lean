import Uniform2754LightScreenChain
import Alias29SrResult
import Alias29TreeKeyLeaf

/-! UNTESTED. The root of the signer, up to its terminal search, is unframed.

`fullNode` is a map of `htLeafM`, and the root is the loop of coefficient routine and `fullNode`, followed by the search `searchTop`. Lifting the chain module and `coefsM_unframed` through
`Routines.loop` and `Routines.compute` leaves one premise, that `searchTop xs` is unframed (`root_unframed_of_search`). The search queries come from `Ctx.ask` through `fillP`, `nextP` and
`batchP`, which are not traced here. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Images.Tree
open scoped ENNReal Classical
noncomputable section

/-- UNTESTED. A map keeps the paths. -/
theorem pathIn_map {A B : Type} (h : Hash) (S : Query → Prop) (f : A → B) (p : OracleComp HashSpec A)
    (hp : PathIn h S p) : PathIn h S (f <$> p) := by
  rw [map_eq_pure_bind]
  exact pathIn_bind h S _ _ hp (pathIn_pure h S _)

/-- UNTESTED. The leaf node of the top layer is unframed. -/
theorem fullNode_unframed (h : Hash) (i : Nat) (co : List Nat) :
    PathIn h (fun q => frame q = none) (fullNode i co) := by
  unfold fullNode
  exact pathIn_map h _ _ _ (htLeafM_unframed h _ _ _ _ _)

/-- UNTESTED. The preparation step is unframed when the coefficient routine is. -/
theorem prepare_unframed (h : Hash) (d : Routines)
    (hc : ∀ g, PathIn h (fun q => frame q = none) (d.coeff g)) (i : Nat) (old : List Nat) :
    PathIn h (fun q => frame q = none) (d.prepare i old) := by
  unfold Routines.prepare
  split
  · exact hc _
  · exact pathIn_pure h _ _

/-- UNTESTED. The loop of the root routines is unframed when its parts are. -/
theorem loop_unframed (h : Hash) (d : Routines)
    (hc : ∀ g, PathIn h (fun q => frame q = none) (d.coeff g))
    (hn : ∀ i co, PathIn h (fun q => frame q = none) (d.node i co)) :
    ∀ k i co xs, PathIn h (fun q => frame q = none) (d.loop k i co xs) := by
  intro k
  induction k with
  | zero => intro i co xs; exact pathIn_pure h _ _
  | succ k ih =>
    intro i co xs
    unfold Routines.loop
    exact pathIn_bind h _ _ _ (prepare_unframed h d hc i co)
      (pathIn_bind h _ _ _ (hn _ _) (ih _ _ _))

/-- UNTESTED. The computation of the root routines is unframed when its loop and its search are. -/
theorem compute_unframed {A : Type} (h : Hash) (d : Routines)
    (f : List Value → OracleComp HashSpec (Option A))
    (hl : PathIn h (fun q => frame q = none) (d.loop 412 0 [] []))
    (hs : ∀ xs, PathIn h (fun q => frame q = none) (f xs)) :
    PathIn h (fun q => frame q = none) (d.compute f) := by
  unfold Routines.compute
  exact pathIn_bind h _ _ _ hl (hs _)

/-- UNTESTED. The coefficient routine of the top operations is unframed. -/
theorem topOps_coeff_unframed (h : Hash) (sk : SecretKey) (g : Nat) :
    PathIn h (fun q => frame q = none) ((topOps sk fullNode).coeff g) := by
  show PathIn h _ (FieldTree.coefsM _ _ _ g)
  exact coefsM_unframed h _ _ _ _

/-- UNTESTED. The loop of the top operations is unframed. -/
theorem topOps_loop_unframed (h : Hash) (sk : SecretKey) :
    PathIn h (fun q => frame q = none) ((topOps sk fullNode).loop 412 0 [] []) :=
  loop_unframed h (topOps sk fullNode) (topOps_coeff_unframed h sk)
    (fullNode_unframed h) 412 0 [] []

-- `searchTop` is irreducible for the next theorem: `PathIn` is a recursor over the program, so
-- any `whnf` of `PathIn h S (searchTop xs)` (the defeq check of `hs`, and the
-- `constructorNameAsVariable` linter on the binder `hs`) would unfold the whole symbolic search.
attribute [local irreducible] Alias29.Images.Tree.searchTop in
/-- UNTESTED. The root of the physical signer is unframed when its terminal search is. -/
theorem root_unframed_of_search (h : Hash) (sk : SecretKey)
    (hs : ∀ xs, PathIn h (fun q => frame q = none) (searchTop xs)) :
    PathIn h (fun q => frame q = none) (Alias29.Images.Tree.root sk) := by
  unfold Alias29.Images.Tree.root
  exact compute_unframed h (topOps sk fullNode) searchTop (topOps_loop_unframed h sk) hs

#print axioms fullNode_unframed
#print axioms loop_unframed
#print axioms compute_unframed
#print axioms topOps_coeff_unframed
#print axioms topOps_loop_unframed
#print axioms root_unframed_of_search
end
end Short2755.Primary.RootGame.Alias29.External.Projection
