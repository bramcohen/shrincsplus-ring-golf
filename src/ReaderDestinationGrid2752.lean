import ReaderDestinationMatch2752
import ReaderCompletedGrid2752
namespace Uniform2752.Machine.Completion
open ShrincsGolf Finset
open Alias29.Contest Alias29.U2754.Images
open Short2755.Primary.RootGame.Alias29.External.Experiment (Seed original)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open Uniform2752.Reuse.Mask (avgKeys nu)
open Uniform2752.Reader.Prep (Tags)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000

variable (s : Submission) (adv : Adversary s.sizes) (D : Finset Query)
    {E : Type} [Fintype E] [Nonempty E] [DecidableEq E]
    (C : E × Halves → Type) [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (x : ∀ e j, C (e,j) → ReaderBase D)
    (h : Places C x (readerBaseDraw s adv D)) (j₀ : Halves)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)
    (y : ∀ e j, C (e,j) → ReaderSample D)

include h j₀ in
theorem destination_grid
    (law : PreservesInstalled C x
      (fun j => installBase D σ sites (readerKey j.1 j.2)) y) :
    ∃ d : Equiv.Perm (ReaderPopulation (Copies C)), ∀ z, (d z).2 = z.2 ∧
      readerInitial s adv D σ sites (base C x h j₀) (d z) =
        y z.1.1 z.2 (z.1.2 (z.1.1,z.2)) := by
  obtain ⟨d,hd⟩ := destination_exists C x _ y law h j₀
  refine ⟨d,fun z => ⟨(hd z).1,?_⟩⟩
  unfold readerInitial
  rw [(hd z).1]
  exact (hd z).2

#print axioms destination_grid
end
end Uniform2752.Machine.Completion
