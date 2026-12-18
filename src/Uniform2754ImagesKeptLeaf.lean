import Uniform2754ImagesKeptCache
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

theorem schemeCost (q : Query) : calls h (ShrincsGolfCandidate.S2795.Scheme.hQuery q) = 1 := rfl

theorem seqCalls {A : Type} (f : ℕ → Effect A) (n i b : ℕ) (all : ∀ j, calls h (f j) = b) :
    calls h (seqM f n i) = n * b := by
  induction n generalizing i with
  | zero => rw [seqM,calls_pure,Nat.zero_mul]
  | succ n ih =>
    rw [seqM,calls_bind,all,calls_bind,ih,calls_pure,Nat.succ_mul]
    omega

theorem coefCalls (seed : BitVec 128) (l tr g : ℕ) :
    calls h (coefsM seed l tr g) = grpCalls l g := by
  rw [coefsM,calls_bind,seqCalls h _ _ _ 1 (fun _ => rfl),calls_pure,Nat.mul_one,Nat.add_zero]

theorem chainCalls (l tr i c s n : ℕ) (x : Node) :
    calls h (htChainM l tr i c s n x) = n := by
  induction n generalizing s x with
  | zero => rfl
  | succ n ih => rw [htChainM,calls_bind,schemeCost,ih,Nat.add_comm]

theorem foldCalls (l tr i c : ℕ) (es : List Node) (s n : ℕ) (x : Node) :
    calls h (foldChainM l tr i c es s n x) = n := by
  induction n generalizing s x with
  | zero => rfl
  | succ n ih => rw [foldChainM,calls_bind,schemeCost,ih,Nat.add_comm]

theorem lastCalls (l tr i : ℕ) (a : BitVec 256) : calls h (leafFinM l tr i a) = 1 := by
  simp only [leafFinM,DBL,cond_true,calls_bind,schemeCost,calls_pure,Nat.add_zero]

theorem leafCalls (i : ℕ) (cs : List ℕ) : calls h (fullNode i cs) = 926 := by
  rw [fullNode,calls_map,htLeafM,calls_bind,seqCalls h _ _ _ 42 ?_,calls_bind,
      seqCalls h _ _ _ 42 ?_,calls_bind,schemeCost,calls_bind,lastCalls,calls_pure]
  · rfl
  all_goals
    intro j
    have e : ([] : List ℕ).getD j 0 = 0 := by simp [List.getD]
    simp only [calls_bind,chainCalls,foldCalls,calls_pure,e,Nat.sub_zero,Nat.add_zero]
    rfl
#print axioms leafCalls

end
end Alias29.U2754.Images.Kept

