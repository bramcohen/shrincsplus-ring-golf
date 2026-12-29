import Uniform2752ReaderResidualRows
import Uniform2752ReaderDrawSplit

/-! Separate fresh starts and full message rows inside the real
reader draw. The table equivalence may depend on the key and raw table. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.U2754.Images
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts TS)
open Short2755.Primary.RootGame.Counter92 (uniform redraw)
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 10000

variable (s : Submission) (adv : Adversary s.sizes) (D : Finset Query)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)
    (R : Type) [Fintype R] [Nonempty R]

abbrev Exterior := SecretKey × RawTable × Coins × R

def exteriorDraw : ProbComp (Exterior R) :=
  ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
    installedDraw fun raw => TS (readerCoinBound s adv) >>= fun coins =>
      uniform R >>= fun w => pure (sk,raw,coins,w)

variable (splitTable : SecretKey → RawTable → (↥D → BitVec 256) ≃ R × Starts × Rows)

def putRows (e : Exterior R) (r : Starts) (rows : Rows) : ReaderSample D :=
  installBase D σ sites e.1
    (e.2.1, (splitTable e.1 e.2.1).symm (e.2.2.2,r,rows), e.2.2.1)

theorem exterior_draw (f : ReaderSample D → ℝ≥0∞) :
    expectedValue (readerDraw s adv D σ sites) f =
      expectedValue (redrawRows (exteriorDraw s adv R) (putRows D σ sites R splitTable)) f := by
  simp only [readerDraw, redrawRows, exteriorDraw, installedDraw, redraw, expectedValue_bind,
    expectedValue_pure, expectedValue_map]
  apply congrArg (expectedValue _)
  funext sk
  apply congrArg (expectedValue _)
  funext layout
  apply congrArg (expectedValue _)
  funext raw
  rw [swap_draw]
  apply congrArg (expectedValue _)
  funext coins
  rw [uniform_split (splitTable sk raw.val)]
  apply congrArg (expectedValue _)
  funext w
  exact uniform_split (Equiv.refl (Starts × Rows)) _

end
end Uniform2752.Machine.Completion
