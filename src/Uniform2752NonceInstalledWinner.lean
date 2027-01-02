import Uniform2752CertificateReader
import Uniform2752NonceInstalledRows2752
import ReaderColumnMaskOnly2752

/-! InstalledWinnerPopulation2752. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

namespace Uniform2752.Reader.ConcretePopulation
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (castQ)
open Short2755.Windows (biasFactor)
open Short2755.Primary.RootGame.Alias29.External (config)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts DigTab tab)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752 (legacy2752)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.KernelMatch (rowBase oldEligible)
open _root_.Uniform2752.Reader.ConcreteKernel
  (DecodedKernel liftedMemberTab2752 liftedMove2752 tagRow_of_perm obsHead_of_perm
   idle_of_perm rowCount_card_of_perm)
open _root_.Uniform2752.Reader.MenuMaskStable
  (replaceTableSlot columnLaw_of_fiber_shift liftedRoom_of_columnLaw)
open _root_.Uniform2752.Reader.SourceObservation (gridTag)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (PairGrid)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped ENNReal Classical BigOperators
noncomputable section

namespace ConcretePopulationSpec
open _root_.Uniform2752.Reader.ConcreteKernel
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book

structure InstalledRows
    (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidBase (bank a Q) input)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw)
    (panels : (tagInputs2752 (domain a Q)
        (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
        (paidBase (bank a Q) input) sel).T.B →
      PhysicalTag _root_.Alias29.U2752.SignerLog.sub.sizes Empty) : Type 1 where
  d : DirectData (Member
    (F a Q input)
    (tg a Q input sel).T
    a (domain a Q) (Tp (min 4 (Q - 2)) × Fin (InstalledPosterior.decoded a Q input).N))
  orderedRoom :
    let D := domain a Q
    let hb := bank a Q
    let T := (tg a Q input sel).T
    letI := liftedMemberTab2752 (F a Q input) T a D Q
      (Fin (InstalledPosterior.decoded a Q input).N)
      (installedFresh (input := input) (sel := sel))
      (installedFresh_same (input := input) (sel := sel))
    SignedRow.Room (directRows d hb) Q (sites a Q)
  proposal : Rows (tg a Q input sel).T a (domain a Q) (Fin (InstalledPosterior.decoded a Q input).N) →
    Option (tg a Q input sel).T.B
  obsHead_fresh : Rows (tg a Q input sel).T a (domain a Q) (Fin (InstalledPosterior.decoded a Q input).N) →
    Starts × DigTab
  activeCount : ∀ b (r : Starts) (H : DigTab),
    let D := domain a Q
    let hb := bank a Q
    let F := F a Q input
    let tg := tg a Q input sel
    castQ ((((univ.filter fun e : Rows tg.T a D (Fin (InstalledPosterior.decoded a Q input).N) =>
      (installedFresh (input := input) (sel := sel)) e = true ∧ proposal e = some b ∧ obsHead_fresh e = (r, H)).card : ℚ) /
      (Fintype.card (Rows tg.T a D (Fin (InstalledPosterior.decoded a Q input).N)) : ℚ))) =
    castQ (tg.T.w b) *
      Pr[= r | tab (fun _ : Message =>
        (config (Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.gameAt F tg.T Q
          (slots tg.T a Q panels b) tg.hu b)).r0Dist)] *
      Pr[= H | tab (fun _ : Salt × Message =>
        Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.optionsAt F tg.T Q
          (slots tg.T a Q panels b) b)]
  complete : _root_.Alias29.U2752.SignerLog.sub.Completeness

variable {a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes} {Q : ℕ}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}
  {sel : (forwardLeaves (domain a Q) (bank a Q)
      (paidBase (bank a Q) input)).2.2.LiveLeaf
    (fun k => usable (productFail (L2752 (domain a Q))
      (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw}
  {panels : (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B →
    PhysicalTag _root_.Alias29.U2752.SignerLog.sub.sizes Empty}

def installedPopulation (R : InstalledRows a Q input sel panels) :
    ConcretePopulationSpec a Q input sel panels where
  B_ker := RawTable
  X_ker := InstalledPosterior.Payload
  finB := inferInstance
  finX := inferInstance
  ker := InstalledPosterior.kernel a Q input
  dk := InstalledPosterior.decoded a Q input
  fresh' := installedFresh (input := input) (sel := sel)
  same' := installedFresh_same (input := input) (sel := sel)
  d := R.d
  orderedRoom := R.orderedRoom
  tagRow_fresh := fun e =>
    if installedFresh (input := input) (sel := sel) e then R.proposal e else none
  obsHead_fresh := R.obsHead_fresh
  hdead := by
    intro e he
    simp [he]
  freshRowCount := by
    intro b₀ b r H D hb C F tg
    refine Eq.trans ?_ (R.activeCount b r H)
    refine congrArg (fun X : Finset (Rows tg.T a D (Fin (InstalledPosterior.decoded a Q input).N)) =>
      castQ ((X.card : ℚ) / (Fintype.card (Rows tg.T a D (Fin (InstalledPosterior.decoded a Q input).N)) : ℚ))) ?_
    ext e
    cases h : installedFresh (input := input) (sel := sel) e <;> simp [h]
  complete := R.complete

open Uniform2754.Compiler
open DirectColumn (MaskFields orderedMaskColumnLaw)

/-- Use the normalized posterior's column law on the same rows that
the installed population will order and place in its fallback. -/
theorem installedOrderedRoomOfMaskFields
    (point : PointOwner) (menu : Menu Supplier.Var)
    (d : DirectData (Member (F a Q input) (tg a Q input sel).T a (domain a Q)
      (Tp (min 4 (Q - 2)) × Fin (InstalledPosterior.decoded a Q input).N)))
    (f : OwnerInputs (Member (F a Q input) (tg a Q input sel).T a (domain a Q)
      (Tp (min 4 (Q - 2)) × Fin (InstalledPosterior.decoded a Q input).N)))
    (pin : MaskFields (tg a Q input sel).T a Q (InstalledPosterior.decoded a Q input)
      (fun t => t.2.1.1) (F a Q input)
      (installedFresh (input := input) (sel := sel))
      (installedFresh_same (input := input) (sel := sel)) menu d) :
    letI := liftedMemberTab2752 (F a Q input) (tg a Q input sel).T a (domain a Q) Q
      (Fin (InstalledPosterior.decoded a Q input).N)
      (installedFresh (input := input) (sel := sel))
      (installedFresh_same (input := input) (sel := sel))
    SignedRow.Room (directRows (orderedData d (offerInputs input f)) (bank a Q)) Q (sites a Q) := by
  letI := liftedMemberTab2752 (F a Q input) (tg a Q input sel).T a (domain a Q) Q
    (Fin (InstalledPosterior.decoded a Q input).N)
    (installedFresh (input := input) (sel := sel))
    (installedFresh_same (input := input) (sel := sel))
  obtain ⟨law⟩ := orderedMaskColumnLaw (tg a Q input sel).T a Q
    (InstalledPosterior.decoded a Q input) (InstalledPosterior.flat a Q input)
    (fun t => t.2.1.1) (sites a Q) (F a Q input)
    (installedFresh (input := input) (sel := sel))
    (installedFresh_same (input := input) (sel := sel)) input (bank a Q) point menu d f pin
  exact law.room (Q - 6)

/-- Pin the actual member data before rebuilding the ordered cache. -/
theorem installedPinnedRoom
    (point : PointOwner) (menu : Menu Supplier.Var)
    (d : DirectData (Member (F a Q input) (tg a Q input sel).T a (domain a Q)
      (Tp (min 4 (Q - 2)) × Fin (InstalledPosterior.decoded a Q input).N)))
    (f : OwnerInputs (Member (F a Q input) (tg a Q input sel).T a (domain a Q)
      (Tp (min 4 (Q - 2)) × Fin (InstalledPosterior.decoded a Q input).N))) :
    letI := liftedMemberTab2752 (F a Q input) (tg a Q input sel).T a (domain a Q) Q
      (Fin (InstalledPosterior.decoded a Q input).N)
      (installedFresh (input := input) (sel := sel))
      (installedFresh_same (input := input) (sel := sel))
    let pinned := DirectColumn.pinData (tg a Q input sel).T a Q
      (InstalledPosterior.decoded a Q input) (fun t => t.2.1.1) (F a Q input)
      (installedFresh (input := input) (sel := sel))
      (installedFresh_same (input := input) (sel := sel)) menu d
    let ordered := orderedData pinned (offerInputs input f)
    SignedRow.Room (directRows ordered (bank a Q)) Q (sites a Q) ∧
      orderedData ordered (offerInputs input f) = ordered := by
  dsimp only
  exact ⟨installedOrderedRoomOfMaskFields point menu _ f
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩

#print axioms installedPinnedRoom
#print axioms installedOrderedRoomOfMaskFields
#print axioms installedPopulation
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
