import Uniform2754ChainServiceSaltMachineNewTrace

namespace Uniform2753.Service.Crown
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Images.FieldTree.Sr (PEnt PSt HalfP Tr VT)
open Alias29.Shortage Alias29.U2753 OracleComp OracleSpec Alias29.Contest
open Uniform2753.Top (label bucketCount)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option pp.maxSteps 500

attribute [local irreducible] evalWithAnswerFn buffer populate Leaf.bundle Leaf.recordTo
variable (seed : BitVec 128)

theorem buffer_map (n : ℕ) : eraseBuffer <$> buffer seed n = populate seed n := by
  induction n with
  | zero => rw [buffer,populate,map_pure] <;> rfl
  | succ n ih =>
    rw [buffer,populate,←ih,map_bind,bind_map_left]
    apply congrArg (Bind.bind (buffer seed n))
    funext b
    simp only [map_bind,map_pure,eraseBuffer]

theorem bufferAt (h : Hash) (n lf : ℕ) (live : lf < n) :
    let b := evalWithAnswerFn h (buffer seed n)
    (b.2.1 lf,b.2.2 lf) = evalWithAnswerFn h (Leaf.preview 3 0 lf seed) := by
  induction n with
  | zero => omega
  | succ n ih =>
    try dsimp only
    rw [buffer,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_bind,
        evalWithAnswerFn_pure]
    dsimp only
    by_cases e : lf = n
    · subst lf
      have same := lastCoefs h seed n
      rw [populate,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_bind,
        evalWithAnswerFn_pure,← buffer_map,evalWithAnswerFn_map] at same
      dsimp only [eraseBuffer] at same
      rw [Function.update_self,Function.update_self,same,Leaf.preview,evalWithAnswerFn_bind] <;> rfl
    · rw [Function.update_of_ne e,Function.update_of_ne e]
      exact ih (by omega)

#print axioms buffer_map
#print axioms bufferAt
end
end Uniform2753.Service.Crown
