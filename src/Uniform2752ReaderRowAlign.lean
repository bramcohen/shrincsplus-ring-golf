import Uniform2752ReaderMaskAlign
import Uniform2752ReaderRecord

/-! Specialize the common status law to the four row factors.
Only constancy of the key record on the chosen representatives
matters. The record type itself need not be a singleton. -/
namespace Uniform2752.Machine.Completion.MaskAlign
open ShrincsGolf Alias29.U2754.Images
open Uniform2752.Reuse.Mask OracleComp
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {D : Finset Query} {K : Type} {κ : SecretKey → K}
    {Ut : RawTable → SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D))}
    {Us : RawTable → SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D))}
    {Ub : RawTable → SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D))}
    {Uo : RawTable → SecretKey → OwnerRow (layoutDeep D)}
    (f : RowFactors (D := D) κ Ut Us Ub Uo)
    (p : ProbComp (ReaderBase D)) (j₀ : Halves)

theorem rows (same : ∀ k k', f.rep (κ k) = f.rep (κ k')) :
    Align.SameLaw p (bit D (W2752 Ut Us Ub Uo)) j₀ := by
  apply common
  intro ρ k k'
  rcases f with ⟨rep, ht, hs, hb, ho⟩
  change ∀ k k', rep (κ k) = rep (κ k') at same
  rw [ht, hs, hb, ho]
  unfold W2752
  dsimp only
  rw [same k k']

include f in
theorem constant_record (same : ∀ k k', κ k = κ k') :
    Align.SameLaw p (bit D (W2752 Ut Us Ub Uo)) j₀ :=
  rows f p j₀ (fun k k' => congrArg f.rep (same k k'))

end
end Uniform2752.Machine.Completion.MaskAlign
