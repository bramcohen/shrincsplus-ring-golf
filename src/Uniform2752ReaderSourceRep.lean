import Uniform2752ReaderHistogramSource
import ReaderCompletedGrid2752

/-! The same leaf weights used for both branch counts represent
the normalized source distribution of the completed reader. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolf Alias29.U2754.Images
open Short2755.Primary.RootGame.Alias29.External.Experiment (Seed original)
open Uniform2752.Reuse.Mask (avgKeys nu)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 10000

variable (s : Submission) (adv : Adversary s.sizes) (D : Finset Query)
    {I Z : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    [DecidableEq (RawTable × Seed D)]
    (L : I × Halves → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (loc : ∀ i j, L (i,j) → Z) (key : Z → RawTable × Seed D)
    (x : ∀ i j, L (i,j) → ReaderBase D)

theorem source_rep (h : Places L x (readerBaseDraw s adv D))
    (reads : ∀ i j c, key (loc i j c) = expose D j (x i j c)) :
    (histogram L loc key).Represents (avgKeys nu (original D)) := by
  let j₀ : Halves := (0,0)
  refine histogram_source L loc key (sourceReplica s adv D (_root_.Uniform2752.Machine.Completion.base L x h j₀)) (src L x h j₀) ?_
  intro z
  exact (source_apply s adv D L x h j₀ z).trans
    (reads z.1.1 z.2 (z.1.2 (z.1.1,z.2))).symm

end
end Uniform2752.Machine.Completion
