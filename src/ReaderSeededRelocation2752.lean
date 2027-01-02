import ReaderJointOwnerReads2752
import ReaderSeededPopulation2752

/-! Realize a relocated decoder ticket in the installed member population. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752 (SignerLog legacy2752)
open _root_.Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec (F)
open _root_.Uniform2752.Reader.ConcreteKernel (liftedPerm2752_row)
open _root_.Uniform2752.Reader.KernelMatch (matchedPerm2752 matchedPerm2752_spec oldEligible)
open _root_.Uniform2752.Reader.SourceObservation (stripPrefix)
open _root_.Uniform2752.Reader.PM (quarter_book)
open _root_.Uniform2752.Reader.QuarterShift (realignAfterDeep)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp deepAt)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed (base)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open DirectColumn (SeedWords)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

variable (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)

/-- Invert the installed row permutation at a fresh row and put back the reserved prefix. -/
def memberOfFreshRow (e : SeededRows a Q input) (prefix : Tp (min 4 (Q - 2)))
    (live : rowFresh a Q input e = true) : SeededMember a Q input := by
  let T := seededTags a Q input
  let D := domain a Q
  let R := Fin (decoded a Q input).N
  let m := matchedPerm2752 (F a Q input) T a D R (rowFresh a Q input) (seededSame a Q input)
  let old := m.symm e
  refine ⟨(stripPrefix T a D Q R).symm (old, prefix), ?_⟩
  have event := (matchedPerm2752_spec (F a Q input) T a D R
    (rowFresh a Q input) (seededSame a Q input) old).2
  change rowFresh a Q input (m old) = oldEligible (F a Q input) T a D R old at event
  rw [show m old = e from m.apply_symm_apply e, live] at event
  exact of_decide_eq_true event.symm

theorem movedRow_memberOfFreshRow (e : SeededRows a Q input) (prefix : Tp (min 4 (Q - 2)))
    (live : rowFresh a Q input e = true) :
    movedRow a Q input (memberOfFreshRow a Q input e prefix live) = e := by
  unfold movedRow _root_.Uniform2752.Reader.ConcreteKernel.freshAtMember
  rw [liftedPerm2752_row]
  simp only [memberOfFreshRow, Equiv.apply_symm_apply]

/-- A relocated ticket gives a fresh row with the same observation head and reserved prefix. -/
theorem member_realign (u : SeededMember a Q input) (S' : SeedWords)
    (after : Tables (domain a Q))
    (agree : ∀ q : ↥(domain a Q),
      let e := movedRow a Q input u
      deepAt (base (rowValue a Q input e).1 (extend (domain a Q) ∅ e.2.2.1)) q.val = none →
        after q = e.2.2.1 q) :
    let e := movedRow a Q input u
    let x := rowValue a Q input e
    let aligned := realignAfterDeep (domain a Q) (quarter_book (bank a Q)) x.1 S' e.2.2.1 after
    ∃ v : SeededMember a Q input,
      let g := movedRow a Q input v
      g.2.1 = e.2.1 ∧ g.2.2.2.1 = e.2.2.2.1 ∧ g.2.2.1 = aligned ∧
        rowValue a Q input g = (S', x.2) ∧ v.val.2.2.2.2.1 = u.val.2.2.2.2.1 ∧
        obsHead a Q input g = obsHead a Q input e := by
  intro e x aligned
  let y : Payload := (S', x.2)
  let pairing := decoded_fiber_realign a Q input e.2.1.1 e.2.2.1 after x y rfl agree
  let j := pairing ⟨e.2.2.2.2, rfl⟩
  let g : SeededRows a Q input := (e.1, e.2.1, aligned, e.2.2.2.1, j.val)
  have value : rowValue a Q input g = y := j.property
  obtain ⟨decisions, carry, words⟩ :=
    posterior_inputs_realign a Q input e.2.1.1 e.2.2.1 after x.1 S' agree
  have sourceFresh := movedRow_fresh a Q input u
  have live : rowFresh a Q input g = true := by
    change decide (usable (rowDecisions a Q input e.2.1.1 e.2.2.1 x.1)) = true at sourceFresh
    change decide (usable (rowDecisions a Q input e.2.1.1 aligned (rowValue a Q input g).1)) = true
    rw [value, ← decisions]
    exact sourceFresh
  have sameDecoder : rowDecoder a Q input e.2.1.1 e.2.2.1 x.1 =
      rowDecoder a Q input e.2.1.1 aligned S' := by
    simp only [rowDecoder, decisions, carry]
  have sameHead : obsHead a Q input g = obsHead a Q input e := by
    simp only [obsHead, rowShifted, targetDecoder_normalizedShift, value]
    rw [← sameDecoder, ← words]
  let v := memberOfFreshRow a Q input g u.val.2.2.2.2.1 live
  refine ⟨v, ?_⟩
  dsimp only
  rw [show movedRow a Q input v = g from movedRow_memberOfFreshRow a Q input g _ live]
  exact ⟨rfl, rfl, rfl, value, rfl, sameHead⟩

#print axioms memberOfFreshRow
#print axioms movedRow_memberOfFreshRow
#print axioms member_realign
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
