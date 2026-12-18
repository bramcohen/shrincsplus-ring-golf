import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Uniform2754ChainPrefixProofInterpolate
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}


variable {Y : Pay} {V : (Fin n → Status) → ℚ}


open Matrix

def canonical (n : ℕ) (Y : Pay) : Expansion n Y :=
  let f : Fin (n+1) → ℚ := fun i => (i.val : ℚ)
  let A := vandermonde f
  let v : Mask → ℕ → Fin (n+1) → ℚ := fun m a s => Y m a s.val
  { base := f
    factor := fun m t a => (v m a ᵥ* A⁻¹) t
    exactAt := by
      intro m a s _ hs
      have hf : Function.Injective f := by
        intro i j e
        apply Fin.ext
        exact_mod_cast (show (i.val:ℚ) = j.val from e)
      have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hf)
      have hv : v m a ᵥ* A⁻¹ ᵥ* A = v m a := by
        rw [vecMul_vecMul,nonsing_inv_mul A hA,vecMul_one]
      exact (congrFun hv (⟨s,by omega⟩ : Fin (n+1))).symm }

#print axioms canonical
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
