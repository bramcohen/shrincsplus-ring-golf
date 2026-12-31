import Uniform2752FailureMask
namespace Uniform2752.Reuse.Mask
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolf ShrincsGolfCandidate.CodeW Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Short2755.Primary.RootGame.FitsCert
open ShrincsGolfCandidate.Match (pr pr_mono pr_equiv)
open Uniform2752.CarryPath (Policy Table)
open Uniform2752.CountScreen (data)
open Alias29.SignRetry (exhausted)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 40000
variable {D : Finset Query}
structure Scan {A : Type} (L : RowLayout D A) (ℓ : ℕ) where
 draw : ∀ a, Fin (data ℓ).offers ↪ L.J a
 State : Type
 policy : A → Policy ℓ State
 init : A → (D → Ans) → State
 init_fixed : ∀ a (y y' : D → Ans),
  (∀ d ∈ L.F a, (∀ j, L.block a j ≠ d) → y d = y' d) → init a y = init a y'
namespace Scan
variable {A : Type} [Fintype A] {L : RowLayout D A} {ℓ : ℕ} (S : Scan L ℓ)
def word : Ans ≃ Uniform2752.CarryPath.Raw :=
 ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
end Scan
end
end Uniform2752.Reuse.Mask
