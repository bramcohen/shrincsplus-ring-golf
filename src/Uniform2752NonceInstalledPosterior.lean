import Uniform2752NonceFreshSplit
import Uniform2752NoncePoolScope
import Uniform2752NoncePaidBase
import ReaderPosteriorTables2752
import ReaderFocusedFoot2752
import Uniform2752ReaderPanels

/-! See `docs/reduction/NonceSlotMarginal2752.md`. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open _root_.Alias29.U2752.Top renaming markFor → markForLeaf
open _root_.Alias29.Contest (extend)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Uniform2752.Reader.PM (quarter_book)
open _root_.Uniform2752.Reader.QuarterShift (phiShiftEquiv)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reuse.Mask.LogRows (decisions)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank messages)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed (msg_low)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (normalized mixed keptScan)
open _root_.Uniform2752.Reader.FocusedFoot (extra_scan_fixed)
open _root_.Uniform2752.Reader.PlaceLayers (layerLeaves)
open _root_.Uniform2752.Reader.Program (queryList)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical (decoderP)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (quietScan)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open DirectColumn (SeedWords SaltWords)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (FibTab msg)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000

abbrev Payload := SeedWords × SaltWords × SecretKey × (↥msgCoordinates → BitVec 256) × Option FibTab

variable {D : Finset Query}

private def carryPair (pair : Node × Node) : Carry point2752 :=
  fun s _ _ _ _ => ⟨markForLeaf pair s.2.2.2.val, _root_.Alias29.U2752.Top.token_lt _⟩

private def carryAt (raw : RawTable) (table : Tables D) : Carry point2752 :=
  carryPair ((normalized raw (extend D ∅ table)).getD (0,0))

/-- The token of the normalized top pair on the cleaned table, at the given HT3 place. -/
def carryOfTop (raw : RawTable) (h : Tables D) : Carry point2752 := carryAt raw (cleanTab h)

theorem carryOfTop_eq_pair (raw : RawTable) (h : Tables D) :
    carryOfTop raw h = fun s _ _ _ _ =>
      ⟨markForLeaf ((normalized raw (extend D ∅ (cleanTab h))).getD (0,0)) s.2.2.2.val,
        _root_.Alias29.U2752.Top.token_lt _⟩ := rfl

theorem carry_on_queries (raw : RawTable) (h g : Tables D) :
    let H := extend D ∅ (cleanTab h)
    let G := extend D ∅ (cleanTab g)
    (∀ q ∈ queryList (mixed raw H) (layerLeaves 0 3 0), mixed raw H q = mixed raw G q) →
    (∀ q, keptScan raw H q → H q = G q) →
    carryOfTop raw h = carryOfTop raw g := by
  intro H G leaves keep
  exact congrArg (fun pair => carryPair (pair.getD (0,0))) (extra_scan_fixed leaves keep).1

theorem carry_splice (raw : RawTable) (h : Tables D) (dummy : ↥msgCoordinates → BitVec 256) :
    carryOfTop raw (spliceMsg h dummy) = carryOfTop raw h :=
  congrArg (carryAt raw) (cleanTab_spliceMsg h dummy)

variable (a : Adversary signSub.sizes) (Q : Nat)
    (input : Input legacy2752.sizes .sign)

/-- The same shift is used by the paid-row freshness test and the posterior decoder. -/
def shift (s : SeedWords) : Equiv.Perm (Tables (domain a Q)) :=
  phiShiftEquiv (domain a Q) (quarter_book (bank a Q)) s

theorem carry_shift (raw : RawTable) (h : Tables (domain a Q)) (s : SeedWords) :
    carryOfTop raw (shift a Q s h) = carryOfTop raw h :=
  congrArg (carryAt raw) (cleanTab_phiShift (quarter_book (bank a Q)) s h)

def rowDecisions (h : Tables (domain a Q)) (s : SeedWords) :=
  decisions (bank a Q) (paidBase (bank a Q) input) (shift a Q s h)

def observedWords (h : Tables (domain a Q)) (rm : Salt × Message) : BitVec 256 :=
  h ⟨msg rm.1 rm.2, messages a Q rm.1 rm.2⟩

theorem observedWords_eq {h g : Tables (domain a Q)}
    (agree : ∀ q ∈ domain a Q, q.2.toNat % 256 = 3 →
      extend (domain a Q) ∅ h q = extend (domain a Q) ∅ g q) :
    observedWords a Q h = observedWords a Q g := by
  funext rm
  have mem := messages a Q rm.1 rm.2
  have same := agree (msg rm.1 rm.2) mem (msg_low rm.2 rm.1)
  simpa only [observedWords, extend, dif_pos mem] using same

/-- The posterior for the paid base, normalized top carry, and observed message replies. -/
def kernel : RawTable → Tables (domain a Q) → Payload → ℚ :=
  posteriorKernel
    (fun _ h s => decide (usable (rowDecisions a Q input h s)))
    (fun raw h s => decoderP point2752 (quietScan (carryOfTop raw (shift a Q s h)))
      (rowDecisions a Q input h s))
    (fun _ h => observedWords a Q h)

/-- Preservation of the three observable inputs suffices for equality of the weight. -/
theorem kernel_congr (raw : RawTable) {h g : Tables (domain a Q)} (x : Payload)
    (decisionsEq : rowDecisions a Q input h x.1 = rowDecisions a Q input g x.1)
    (carryEq : carryOfTop raw h = carryOfTop raw g) (wordsEq : observedWords a Q h = observedWords a Q g) :
    kernel a Q input raw h x = kernel a Q input raw g x := by
  simp only [kernel, posteriorKernel, posteriorProductWt, carry_shift,
    decisionsEq, carryEq, wordsEq]

def decoded : DecodedKernel (kernel a Q input) := by
  unfold kernel
  exact posteriorDecodedKernel _ _ _

theorem flat : Marginal.Flat (kernel a Q input) := by
  unfold kernel
  exact posteriorKernel_flat _ _ _

/-- The marginal consumed by `certificate_same` for this decoder and seed projection. -/
theorem seed_count (raw : RawTable) (h : Tables (domain a Q)) (s : SeedWords) :
    (Fintype.card {i : Fin (decoded a Q input).N //
      ((decoded a Q input).dec raw h i).1 = s} : ℚ) =
    ((decoded a Q input).N : ℚ) / Fintype.card SeedWords :=
  Marginal.seed_fibre_mass (decoded a Q input) (flat a Q input) raw h s

#print axioms carryOfTop
#print axioms carry_on_queries
#print axioms carry_shift
#print axioms carry_splice
#print axioms observedWords_eq
#print axioms kernel_congr
#print axioms decoded
#print axioms flat
#print axioms seed_count
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
