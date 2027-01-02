import ReaderConcretePopulation2752
import ReaderMeasureLawBridge2752
import Uniform2752ReaderTags

/-! The common discarded proportion of the measured and installed reader
populations. See ReaderMeasuredIssued2752. -/

namespace Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec

open ShrincsGolf
open _root_.Alias29.U2752 (SignerLog legacy2752)
open _root_.Uniform2752.Reader.Prep (Draw)
open _root_.Uniform2752.Reader.Prep.Measure (Factory active fullTree projected tags)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves)
open _root_.Uniform2752.Reuse.Mask.LogRows (failure)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 35000

variable {a : Adversary SignerLog.sub.sizes} {Q : ℕ}
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {sel : (forwardLeaves (domain a Q) (bank a Q) (C a Q input)).2.2.LiveLeaf
      (fun k => usable (F a Q input k)) → Draw}
    {panels : (tg a Q input sel).T.B → PhysicalTag SignerLog.sub.sizes Empty}

theorem measuredIssuedDiscarded (S : ConcretePopulationSpec a Q input sel panels)
    {coin : Draw} {V : Type} (f : Factory (domain a Q) coin V) (n : ℕ)
    (same : f.policy.norm = C a Q input)
    (choose : (projected coin (fullTree (domain a Q) coin) f.direct.pad.book n
        f.placement.routes.copies).LiveLeaf
      (fun k => usable (failure f.policy.hb f.policy.norm k)) → Draw) :
    let B := f.direct.pad.book
    let on := active f.policy.hb f.policy.norm coin (fullTree (domain a Q) coin) B n
    (Fintype.card {ω // ¬ on ω} : ℚ) * Fintype.card (S.P.space (Q - 6)) =
      (Fintype.card {ω : S.P.space (Q - 6) // ¬ S.B.usable ω} : ℚ) * Fintype.card (B.space.Rows n) := by
  let B := f.direct.pad.book
  let tree := fullTree (domain a Q) coin
  let on := active f.policy.hb f.policy.norm coin tree B n
  let Tm := tags f.policy.hb f.policy.norm coin tree B n f.placement.routes.copies choose
  have measured := f.popgate_count n choose
  have hF : failure f.policy.hb f.policy.norm = F a Q input := by rw [same] <;> rfl
  have eq : lostMass (failure f.policy.hb f.policy.norm) Tm =
      lostMass (F a Q input) (tg a Q input sel).T :=
    (congrArg (fun F₀ => lostMass F₀ Tm) hF).trans
      (lostMass_eq_of_rep (F a Q input) Tm (tg a Q input sel).T
        measured.1 (tg a Q input sel).rep_tags)
  have count :
      (Fintype.card {ω // ¬ on ω} : ℚ) =
        lostMass (failure f.policy.hb f.policy.norm) Tm * Fintype.card (B.space.Rows n) :=
    measured.2.2.2
  change (Fintype.card {ω // ¬ on ω} : ℚ) * Fintype.card (S.P.space (Q - 6)) =
    (Fintype.card {ω : S.P.space (Q - 6) // ¬ S.B.usable ω} : ℚ) * Fintype.card (B.space.Rows n)
  rw [count, S.count, eq] <;> ring

#print axioms measuredIssuedDiscarded

end
end Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec
