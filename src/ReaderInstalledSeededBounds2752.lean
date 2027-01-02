import ReaderInstalledSuffixBill2752

/-! The grid bound obtained from one concrete installed Reader specification. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log

open ShrincsGolf
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open _root_.Alias29.U2752 (SignerLog legacy2752)
open _root_.Alias29.U2754.Images (RawTable Bank)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.Prep (Draw)
open _root_.Uniform2752.Reader.ConcretePopulation (ConcretePopulationSpec)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling

set_option autoImplicit false
noncomputable section

theorem seededGridBounds
    {a : Adversary SignerLog.sub.sizes} {Q : ℕ}
    {low : 380724 ≤ Q} {hi : Q - 2 ≤ 2 ^ 127}
    {input : Input legacy2752.sizes .sign}
    {sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidBase (bank a Q) input)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw}
    {proj : TagLeafProjection (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))
      (bank a Q) (paidBase (bank a Q) input) sel).T.B}
    {S : ConcretePopulationSpec a Q input sel (proj.panels (domain a Q) _)}
    (spec : ConcreteDirectSpec a Q low hi input sel proj S)
    (b₀ : (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))
      (bank a Q) (paidBase (bank a Q) input) sel).T.B) :
    let D := domain a Q
    let C := paidBase (bank a Q) input
    let Ut := fun (_ : RawTable) (_ : SecretKey) => Ut₀ (bank a Q) C
    let Us := fun (_ : RawTable) (_ : SecretKey) => Us₀ (bank a Q) C
    let Ub := fun (_ : RawTable) (_ : SecretKey) => Ub₀ (bank a Q) C
    let Uo := fun (_ : RawTable) (_ : SecretKey) => Uo₀ (bank a Q) C
    let tg := tagInputs2752 D Ut Us Ub Uo (bank a Q) C sel
    let F := productFail (L2752 D) (W2752 Ut Us Ub Uo)
    let h := remainingReaderHypotheses_of_spec spec
    GridBounds F tg.T Q (slots tg.T a Q (proj.panels D tg.T) b₀)
      tg.hu S.B.usable (S.B.score a Q) h.fee h.η := by
  exact (boundsOpenOfInputs (remainingReaderHypotheses_of_spec spec) b₀).bounds

#print axioms seededGridBounds

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
