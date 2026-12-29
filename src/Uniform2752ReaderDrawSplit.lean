import ReaderInitialLaw2752
import Uniform2752ReaderKeySlice

/-! Convert the full reader draw to the installed inputs of lift_image.
Each sample has a unique key even when different base tables install
to the same sample. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.U2754.Images ShrincsGolfCandidate.CodeW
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
    [DecidableEq (ReaderSample D)]


theorem reader_split (t : ReaderSample D) :
    Pr[= t | uniform (Fin (2^128) × Fin (2^128)) >>= fun j =>
      installBase D σ sites (readerKey j.1 j.2) <$> readerBaseDraw s adv D] =
      Pr[= t | readerDraw s adv D σ sites] := by
  rw [← atom_mean, ← atom_mean, expectedValue_bind, readerDraw, expectedValue_bind]
  rw [expectedValue_def, expectedValue_def, tsum_fintype, tsum_fintype]
  refine Fintype.sum_equiv readerKeyEquiv _ _ ?_
  intro j
  simp only [uniform, probOutput_uniformSample, Fintype.card_congr readerKeyEquiv,
    expectedValue_map, readerBaseDraw, installedDraw, redraw, expectedValue_bind,
    expectedValue_pure, installBase]
  rfl

variable {I : Type} [Fintype I] [Nonempty I]
    (L : I × (Fin (2^128) × Fin (2^128)) → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (z : ∀ i j, L (i,j) → ReaderSample D)

theorem installed_atoms
    (key : ∀ i j c, (z i j c).1 = readerKey j.1 j.2)
    (joint : ∀ t, Pr[= t | readerDraw s adv D σ sites] =
      ENNReal.ofReal (umean (Fin (2^128) × Fin (2^128)) (fun j => massAt L z j t) : ℝ)) (j : Fin (2^128) × Fin (2^128)) (t : ReaderSample D) :
    Pr[= t | installBase D σ sites (readerKey j.1 j.2) <$> readerBaseDraw s adv D] =
      ENNReal.ofReal (massAt L z j t : ℝ) := by
  refine key_slice L z (fun b => readerKeyEquiv.symm b.1)
    (fun k => installBase D σ sites (readerKey k.1 k.2)) (readerBaseDraw s adv D)
    ?_ (fun k _ => readerKeyEquiv.symm_apply_apply k)
    (fun b => (reader_split s adv D σ sites b).trans (joint b)) j t
  intro i k c
  rw [key]
  exact readerKeyEquiv.symm_apply_apply k

end
end Uniform2752.Machine.Completion
