import Uniform2752ReaderAlignedKeep
import ReaderCompletedGrid2752
import Uniform2752FinalPTops2752

/-! Alignment at the product failure mask. The record used here is
only the usability bit. Its law is automatic for witnesses that depend
on the raw table and ignore the two halves. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolf Alias29.U2754.Images
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open Uniform2752.Reuse.Mask OracleComp
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 15000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 10000

namespace MaskAlign
variable (D : Finset Query) (W : RawTable → SecretKey → Witness D)
    {p : ProbComp (ReaderBase D)} (j₀ : Halves)

def bit (j : Halves) (a : ReaderBase D) : Bool :=
  decide (usable (productFail (L2752 D) W (expose D j a)))

theorem common (indep : ∀ ρ k k', W ρ k = W ρ k') :
    Align.SameLaw p (bit D W) j₀ := by
  apply Align.same_of_fixed
  intro j a
  have eq : productFail (L2752 D) W (expose D j a) =
      productFail (L2752 D) W (expose D j₀ a) := by
    unfold productFail mask L2752 expose
    dsimp only
    rw [indep a.1 (readerKey j.1 j.2) (readerKey j₀.1 j₀.2)]
  unfold bit
  simp only [eq]

variable {E : Type} [Fintype E] [Nonempty E] [DecidableEq E]
    (C : E × Halves → Type) [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (x : ∀ i j, C (i,j) → ReaderBase D)

def keep (i : Copies C) : Prop := Align.record C x (bit D W) j₀ i = true

theorem aligned (placement : Places C x p) (law : Align.SameLaw p (bit D W) j₀) :
    let L := Align.Local C x (bit D W) j₀
    let b := Align.read C x (bit D W) j₀
    (∀ ij, Nonempty (L ij)) ∧ Places L b p ∧
      ∀ i j c, usable (productFail (L2752 D) W (expose D j (b i j c))) ↔
        keep D W j₀ C x i := by
  refine ⟨Align.inhabited C x placement _ j₀ law, Align.places C x placement _ j₀ law, ?_⟩
  intro i j c
  unfold keep
  rw [← Align.fixed C x (bit D W) j₀ i j c]
  simp only [bit, decide_eq_true_eq]

end MaskAlign
end
end Uniform2752.Machine.Completion
