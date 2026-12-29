import ReaderCompletedMaps2752
import ReaderLeafCount2752

/-! ReaderCompletion2752. Apply the placement maps to the two physical
projections of the reader. The destination includes the private tape.
The source key drops this tape before testing usability. -/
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

abbrev Halves := Fin (2^128) × Fin (2^128)

variable (s : Submission) (adv : Adversary s.sizes) (D : Finset Query)
    {E : Type} [Fintype E] [Nonempty E] [DecidableEq E]
    (C : E × Halves → Type) [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (x : ∀ e j, C (e,j) → ReaderBase D)
    (h : Places C x (readerBaseDraw s adv D)) (j₀ : Halves)

def expose (j : Halves) (b : ReaderBase D) : RawTable × Seed D :=
  (b.1, readerKey j.1 j.2, b.2.1)

theorem source_apply (z : ReaderPopulation (Copies C)) :
    (sourceReplica s adv D (base C x h j₀)).out (src C x h j₀ z) =
      expose D z.2 (x z.1.1 z.2 (z.1.2 (z.1.1,z.2))) := by
  have spec := src_spec C x h j₀ z
  change readerSource s adv D (base C x h j₀) (src C x h j₀ z) = _
  unfold readerSource expose
  rw [spec.1, spec.2]

theorem destination_apply (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)
    (step : ∀ e j, C (e,j) → C (e,j)) (z : ReaderPopulation (Copies C)) :
    readerInitial s adv D σ sites (base C x h j₀) (dst C x step h j₀ z) =
      installBase D σ sites (readerKey z.2.1 z.2.2)
        (x z.1.1 z.2 (step z.1.1 z.2 (z.1.2 (z.1.1,z.2)))) := by
  have spec := dst_spec C x step h j₀ z
  unfold readerInitial
  rw [spec.1, spec.2]

variable (bad : RawTable × Seed D → Failures) (keep : E → Prop)
    (stable : ∀ e j c, usable (bad (expose D j (x e j c))) ↔ keep e)

include stable in
theorem source_factor (z : ReaderPopulation (Copies C)) :
    usable (bad ((sourceReplica s adv D (base C x h j₀)).out (src C x h j₀ z))) ↔ keep z.1.1 := by
  rw [source_apply, stable]

include stable h j₀ in
theorem completed_count {Z : Type} [Fintype Z] (T : Tags (RawTable × Seed D) Z)
    (rep : T.Represents (avgKeys nu (original D))) :
    (Fintype.card {ω : Copies C // ¬ keep ω.1} : ℚ) =
      (∑ z ∈ univ.filter (fun z => ¬ usable (bad (T.key z))), T.p z) *
        Fintype.card (Copies C) :=
  reader_leaf_count (sourceReplica s adv D (base C x h j₀)) (src C x h j₀)
    bad (fun ω : Copies C => keep ω.1) (source_factor s adv D C x h j₀ bad keep stable) T rep

#print axioms source_apply
#print axioms destination_apply
#print axioms source_factor
#print axioms completed_count
end
end Uniform2752.Machine.Completion
