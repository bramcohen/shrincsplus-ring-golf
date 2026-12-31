import VerifierPathFullModel

/-! Statement and proofs; built by the lead before landing.

On the last tree the verifier's direction is the leaf index divided by 256
when the tree is on its deep path. -/
namespace Alias29.U2752.Verifier.PathFull
open PathBudget (leafIndex shallow repeats cutoff)
set_option autoImplicit false

theorem deep_direction (k : Fin 4) (lf : Word) (hlf : lf.toNat < 312)
    (sh : shallow k 3 = 0) : (direction k 3 lf).toNat = lf.toNat / 256 := by
  have rep : repeats k (3 : Fin 4).succ = 7 := by
    revert sh; revert k; decide
  have cut : cutoff 3 = 312 := by decide
  have li : leafIndex 3 lf = lf := by
    unfold leafIndex
    rw [if_pos (by omega)]
  unfold direction
  rw [li, rep]
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

#print axioms deep_direction
end Alias29.U2752.Verifier.PathFull
