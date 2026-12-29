import Uniform2752ReaderRecordMean
import Uniform2752ReaderTags

/-! Use the reconstructed mask for the game, decoder and conditional
charge. The law of the tag and the choice of slot can still depend
on the entire original key. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.RowsPremise
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open ShrincsGolf (Query SecretKey)
open OracleComp OracleSpec OracleComp.EvalDist
open Stopped Stopped.Reader Projection Final2754P.Interval
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Counter92 Final2754
open Strong2754.Physical (decoderP)
open ReaderCharge
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

variable {D : Finset Query}
    {Ut : RawTable → SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D))}
    {Us : RawTable → SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D))}
    {Ub : RawTable → SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D))}
    {Uo : RawTable → SecretKey → OwnerRow (layoutDeep D)}
    (r : RowsPremise D Ut Us Ub Uo)

abbrev maskAt (k : RawTable × Experiment.Seed D) := r.reconstruct (r.record k)

private theorem move_slot {q : ℕ} (s : Slot q) {x y : Failures}
    (e : x = y) (h : usable x) (h' : usable y) :
    s.selected x h = s.selected y h' ∧
      decoderP point2752 s.input x = decoderP point2752 s.input y ∧
      s.chargeAt x h = s.chargeAt y h' := by
  subst x
  exact ⟨rfl,rfl,rfl⟩

theorem same_game {q : ℕ} (s : Slot q) (k : RawTable × Experiment.Seed D)
    (h : usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k)) :
    let m := productFail (L2752 D) (W2752 Ut Us Ub Uo) k
    let h' : usable (r.maskAt k) := (congrArg usable (r.exact_mask k)).mp h
    s.selected m h = s.selected (r.maskAt k) h' ∧
      decoderP point2752 s.input m = decoderP point2752 s.input (r.maskAt k) ∧
      s.chargeAt m h = s.chargeAt (r.maskAt k) h' :=
  move_slot s (r.exact_mask k) h ((congrArg usable (r.exact_mask k)).mp h)

variable {B : Type} [Fintype B] (Q : ℕ)
    (ξ : RawTable × Experiment.Seed D → Law B)
    (slots : RawTable × Experiment.Seed D → B → Slot (Q-2))

theorem record_price :
    expectedValue (avgKeys nu (Experiment.original D))
      (ReaderCharge.amount (productFail (L2752 D) (W2752 Ut Us Ub Uo)) Q ξ slots) =
    expectedValue r.joint (fun z =>
      ReaderCharge.amount (fun _ => r.reconstruct (r.keep z.2)) Q ξ slots z.1) :=
  r.record_mean (fun k f => ReaderCharge.amount (fun _ => f) Q ξ slots k)

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.RowsPremise
