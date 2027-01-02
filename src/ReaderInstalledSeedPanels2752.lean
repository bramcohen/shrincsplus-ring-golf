import ReaderInstalledSeedCount2752
import Uniform2752NonceCleanTag

/-! Installed physical slot for the seed-refined reader count. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2752 (legacy2752 images2752)
open _root_.Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec (F tg)
open _root_.Uniform2752.Reader.PM (quarter_book)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
  (TagRecord tagLeaf clean_spliced_shift)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab tab)
open Short2755.Primary.RootGame.Alias29.External (config)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
  (ReaderLeaf PhysicalTag castQ gameAt optionsAt quietScan)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log (slots)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)

def seededRecord (b : (seededTags a Q input).B) : TagRecord (domain a Q) :=
  let key := tagData a Q input b
  ⟨key.raw, physicalTarget a Q key.raw key.target, (coinSample a).out key.coin, key.fiber⟩

variable (desks : (seededTags a Q input).B → Uniform2754.Compiler.Tape.ReaderService.Desk images2752.sizes)

def seededPanels (b : (seededTags a Q input).B) : PhysicalTag _root_.Alias29.U2752.SignerLog.sub.sizes Empty :=
  (tagLeaf (seededRecord a Q input) desks b).physical

theorem seeded_slot_input (b₀ b : (seededTags a Q input).B) :
    let key := tagData a Q input b
    (slots (seededTags a Q input) a Q (seededPanels a Q input desks) b₀ (some b)).input =
      quietScan (normalizedCarry a Q key.raw key.target) := rfl

theorem seeded_panels_count (b₀ b : (seededTags a Q input).B) (r : Starts) (obs : DigTab) :
    let tg := tg a Q input (seededSelector a Q input)
    let z := slots tg.T a Q (seededPanels a Q input desks) b₀
    castQ ((((univ.filter fun e : SeededRows a Q input =>
      rowFresh a Q input e = true ∧ proposal a Q input e = some b ∧ obsHead a Q input e = (r, obs)).card : ℚ) /
      (Fintype.card (SeededRows a Q input) : ℚ))) =
      castQ (tg.T.w b) *
        Pr[= r | tab (fun _ : Message => (config (gameAt (F a Q input) tg.T Q z tg.hu b)).r0Dist)] *
        Pr[= obs | tab (fun _ : Salt × Message => optionsAt (F a Q input) tg.T Q z b)] :=
  seeded_active_count a Q input b (slots (seededTags a Q input) a Q (seededPanels a Q input desks) b₀)
    (seeded_slot_input a Q input desks b₀ b) r obs

theorem seeded_record_spliced (e : SeededRows a Q input) (b : (seededTags a Q input).B)
    (selected : proposal a Q input e = some b) :
    (seededRecord a Q input b).spliced =
      spliceMsg (shift a Q (rowValue a Q input e).1 e.2.2.1) (rowValue a Q input e).2.2.2.1 := by
  let key := tagData a Q input b
  obtain ⟨raw, _, table, _, _, _⟩ := (proposal_eq_some_iff a Q input e b).mp selected
  change physicalTarget a Q key.raw key.target = _
  rw [← raw, ← table, rowSpliced, physicalTarget_splice, rowShifted, physicalTarget_shift]

theorem seeded_record_alignment (e : SeededRows a Q input) (b : (seededTags a Q input).B)
    (selected : proposal a Q input e = some b) :
    (seededRecord a Q input b).raw = e.2.1.1 ∧
      cleanTab (seededRecord a Q input b).spliced = cleanTab e.2.2.1 ∧
      (seededRecord a Q input b).coins =
        coinAt (seededTags a Q input) a (domain a Q) (Fin (decoded a Q input).N) e := by
  obtain ⟨raw, _, _, coin, _, _⟩ := (proposal_eq_some_iff a Q input e b).mp selected
  refine ⟨raw.symm, ?_, ?_⟩
  · rw [seeded_record_spliced a Q input e b selected]
    exact clean_spliced_shift (quarter_book (bank a Q)) (rowValue a Q input e).1 e.2.2.1
      (rowValue a Q input e).2.2.2.1
  · exact congrArg (coinSample a).out coin.symm

#print axioms seededRecord
#print axioms seeded_slot_input
#print axioms seeded_panels_count
#print axioms seeded_record_spliced
#print axioms seeded_record_alignment
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
