import ReaderReprice2752
import Uniform2752ReaderPhysicalGates

/-! Exactness of the installed test for priced quote replacements. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (castQ)
open Short2755.Windows (floorQ biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Stopped (signal)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.U2752 (images2752 legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open _root_.Alias29.U2752.Verifier.Reference (Decoded)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.SourceObservation (gridTag gridObs gridRow)
open _root_.Uniform2752.Reader.ConcretePopulation (ConcretePopulationSpec)
open _root_.Uniform2752.Reader.KernelMatch (matchedPerm2752 matchedPerm2752_spec oldEligible)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open Uniform2754.Compiler.Tape.ReaderService
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (Tp LiveKind rowFee ind h2_2752 h3_2752 Form)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (Machine Installed)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped ENNReal Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
attribute [local irreducible] frame
namespace Reprice
variable
    {a : ShrincsGolf.Adversary signSub.sizes} {Q : ℕ}
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidBase (bank a Q) input)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → _root_.Uniform2752.Reader.Prep.Draw}
    {proj : TagLeafProjection (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B}
    (S : ConcretePopulationSpec a Q input sel (proj.panels (domain a Q) _))

variable (η : S.P.space (Q - 6) → Half → Half → Prop)
variable (A : (ConcretePopulationSpec.tg a Q input sel).T.B × ReaderLeaf.DeskKey → Bid)

/-- The quote sees every annotated entry list. In particular there is no
extra side condition at keys absent from this particular population. -/
theorem priced_iff_fits {B : Type} (P : B → ReaderLeaf) (bids : B × ReaderLeaf.DeskKey → Bid) :
    (∀ b, Priced ((SignedRow.projected P bids).desk b).quote) ↔ ReaderLeaf.fitsBids bids := by
  constructor
  · rintro h ⟨b, es, q⟩
    rw [← Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical.Data.entry_roundtrip es]
    exact h b (es.map Gated.pack) (fun _ => false) q
  · exact ReaderLeaf.bid_priced P bids

theorem necessary
    (fit : ∀ b, Priced ((SignedRow.projected proj.leaf A).desk b).quote)
    (covered : Covers (proj := SignedRow.projected proj.leaf A) (reprice S A) η) :
    Test S η (fun k => SixBids.row (A k).row) := by
  refine ReaderLeaf.necessary_rows (machinePrograms images2752) a (Q - 2) proj.leaf
    (fun x : Present S => x.val.1)
    (fun x => selectedGame (a := a) (Q := Q) (input := input) (sel := sel) (proj := proj) x.val.1)
    (fun x => obs S x.val.2)
    (fun x => η x.val.2.1 x.val.2.2.1 x.val.2.2.2) (fun x => price S x.val.2) A
    ((priced_iff_fits proj.leaf A).mp fit) ?_ ?_
  · intro x
    exact (covered x.val.1 x.val.1 x.val.2 x.property).1
  · intro x
    exact (covered x.val.1 x.val.1 x.val.2 x.property).2

theorem feasible_iff :
    (∃ bids, (∀ b, Priced ((SignedRow.projected proj.leaf bids).desk b).quote) ∧
      Covers (proj := SignedRow.projected proj.leaf bids) (reprice S bids) η) ↔
    ∃ r, Test S η r := by
  constructor
  · rintro ⟨bids, fit, covered⟩
    exact ⟨_, necessary S η bids fit covered⟩
  · rintro ⟨r, ok⟩
    exact install S η ok

#print axioms priced_iff_fits
#print axioms necessary
#print axioms feasible_iff
end Reprice
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
