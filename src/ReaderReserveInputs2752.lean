import Uniform2752FinalAssembly2752
import Uniform2752ReaderInputs2752

/-! Preserve the installed population before projecting to LogReader.
See ReaderReserveInputs2752.md. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open ShrincsGolf
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752 (legacy2752)
open _root_.Uniform2752.Reader.Prep (Draw)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752 fixedFactors)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder
  (paidBase paidBase_ft paidBase_fs paidBase_fb paidBase_fo)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.ConcretePopulation (ConcretePopulationSpec)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank extra)
open scoped Classical
noncomputable section

def reserveReaderOfInputs
    (a : ShrincsGolf.Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidBase (bank a Q) input)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw)
    (proj : TagLeafProjection (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B)
    (S : ConcretePopulationSpec a Q input sel (proj.panels (domain a Q) _))
    (h : RemainingReaderHypotheses a Q input sel proj S) :
    ReaderInputs a Q :=
  letI : Nonempty (S.P.space (Q - 6)) := S.neSpace
  let D := domain a Q
  let hb := bank a Q
  let C := paidBase hb input
  let Ut := fun (_ : RawTable) (_ : SecretKey) => Ut₀ hb C
  let Us := fun (_ : RawTable) (_ : SecretKey) => Us₀ hb C
  let Ub := fun (_ : RawTable) (_ : SecretKey) => Ub₀ hb C
  let Uo := fun (_ : RawTable) (_ : SecretKey) => Uo₀ hb C
  let tg := tagInputs2752 D Ut Us Ub Uo hb C sel
  { D := D
    Ut := Ut
    Us := Us
    Ub := Ub
    Uo := Uo
    domain := CappedGrid.Sampling.scope_log a (extra a Q)
    ft := fun _ _ => paidBase_ft hb input
    fs := fun _ _ => paidBase_fs hb input
    fb := fun _ _ => paidBase_fb hb input
    fo := fun _ _ => paidBase_fo hb input
    rows := reader_rows D Ut Us Ub Uo
    Z := tg.Z
    fZ := tg.fZ
    T := tg.T
    rep := tg.rep_tags
    hu := tg.hu
    full := tg.full
    I := Empty
    panels := proj.panels D tg.T
    Ω := S.P.space (Q - 6)
    nΩ := S.neSpace
    Usable := S.B.usable
    X := S.B.score a Q
    fee := h.fee
    η := h.η
    bounds := fun b₀ => (boundsOpenOfInputs h b₀).bounds
    transfer := S.transfer
    K := Unit
    κ := fun _ => ()
    factors := fixedFactors (D := D) (Ut₀ hb C) (Us₀ hb C) (Ub₀ hb C) (Uo₀ hb C) }

#print axioms reserveReaderOfInputs

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
