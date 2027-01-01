import VerifierPathFullModel

/-! Statement and proofs; built by the lead before landing.

On the last tree the verifier's direction is one when the tree is on its
shallow path. -/
namespace Alias29.U2752.Verifier.PathFull
open PathBudget (leafIndex shallow repeats cutoff)
set_option autoImplicit false

theorem short_direction (k : Fin 4) (lf : Word) (lo : 312 ≤ lf.toNat) (hi : lf.toNat < 412)
    (sh : shallow k 3 = 1) : (direction k 3 lf).toNat = 1 := by
  have rep : repeats k (3 : Fin 4).succ = 6 := by
    revert sh; revert k; decide
  have cut : cutoff 3 = 312 := by decide
  have li : (leafIndex 3 lf).toNat = lf.toNat - 156 := by
    unfold leafIndex
    rw [if_neg (by omega), cut, BitVec.toNat_sub]
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    omega
  unfold direction
  rw [rep]
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at li ⊢
  omega

#print axioms short_direction
end Alias29.U2752.Verifier.PathFull
