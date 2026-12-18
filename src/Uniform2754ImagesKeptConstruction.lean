import Uniform2754ImagesKeptLeaf
namespace Alias29.U2754.Images.Kept
open ShrincsGolf OracleComp OracleSpec Alias29.Contest
open Alias29.U2754.Images.Format (Sig)
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
set_option exponentiation.threshold 24000

open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (secretAt msg start)
noncomputable section
attribute [local irreducible] secretAt msg

open Alias29.Images.FieldTree
open Alias29.Images.Tree
set_option linter.unusedSimpArgs false
variable (h : Hash)

open Alias29.Images.FieldTree.Sr
def pending (i : ℕ) := 412 - 12*((i+11)/12) + groups i
theorem nextCost (sk : SecretKey) (i : ℕ) (co : List ℕ) (hi : i < 412) :
    calls h ((topOps sk fullNode).prepare i co) + pending (i+1) = pending i := by
  unfold Routines.prepare
  unfold pending
  rw [Alias29.Images.Tree.advance hi]
  split
  · change calls h (coefsM (seed128 sk) 3 0 (i/12)) + _ = _
    rw [coefCalls,grpCalls,grpLeaves,show htN 3 = 412 from rfl]
    unfold refresh
    split <;> omega
  · rw [calls_pure]
    unfold refresh
    split <;> omega

theorem blades (sk : SecretKey) (n i : ℕ) (co : List ℕ) (xs : List Value) (hi : n+i = 412) :
    calls h ((topOps sk fullNode).loop n i co xs) = n*926 + pending i := by
  induction n generalizing i co xs with
  | zero =>
    have ei : i = 412 := by omega
    rw [Routines.loop,calls_pure,ei]
    rfl
  | succ n ih =>
    rw [Routines.loop,calls_bind,calls_bind,ih _ _ _ (by omega)]
    have a := nextCost h sk i co (by omega)
    have leaf (j : ℕ) (ys : List ℕ) : calls h ((topOps sk fullNode).node j ys) = 926 := leafCalls h j ys
    rw [leaf]
    omega
theorem leaves_paid (sk : SecretKey) :
    calls h ((topOps sk fullNode).loop 412 0 [] []) =
    Alt131.tree 3 - Alias29.SearchCost.nodes 3 := by
  rw [blades h sk 412 0 [] [] rfl]
  decide +kernel

theorem charge_log {A : Type} (p : Effect A) : calls h p = (asked h p).length := by
  induction p using OracleComp.inductionOn with
  | pure => rfl
  | query_bind q k ih =>
    change 1 + calls h (k (h q)) = (q :: asked h (k (h q))).length
    rw [ih,List.length_cons,Nat.add_comm]

theorem root_exact (sk : SecretKey) :
    calls h (root sk) = (Alt131.tree 3 - Alias29.SearchCost.nodes 3) +
      (asked h (searchP (htCtx 3 0 (topLeaves sk h)) (htShape 3) 9)).length := by
  rw [root,Routines.compute,calls_bind,leaves_paid,evalLoop,searchTop,calls_map,
      List.map_map,show toNode ∘ fromNode = id from funext to_from,List.map_id,charge_log]
#print axioms root_exact

end
end Alias29.U2754.Images.Kept

