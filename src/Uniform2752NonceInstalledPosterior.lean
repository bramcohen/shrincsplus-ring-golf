import Uniform2752NonceFreshSplit
import Uniform2752NoncePoolScope
import Uniform2752NoncePaidBase
import ReaderPosteriorTables2752
import Uniform2752ReaderPanels

/-! See `docs/reduction/NonceSlotMarginal2752.md`. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf
open _root_.Alias29.U2752 (SignerLog legacy2752 Top)
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Uniform2752.Reader.PM (quarter_book)
open _root_.Uniform2752.Reader.QuarterShift (phiShiftEquiv)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reuse.Mask.LogRows (decisions)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank messages)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (normalized)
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

private def carryAt (raw : RawTable) (table : Tables D) : Carry point2752 :=
  let pair := (normalized raw (extend D ∅ table)).getD (0,0)
  fun s _ _ _ _ => ⟨Top.markFor pair s.2.2.2.val, Top.token_lt _⟩

/-- The token of the normalized top pair on the cleaned table, at the given HT3 place. -/
def carryOfTop (raw : RawTable) (h : Tables D) : Carry point2752 := carryAt raw (cleanTab h)

theorem carry_splice (raw : RawTable) (h : Tables D) (dummy : ↥msgCoordinates → BitVec 256) :
    carryOfTop raw (spliceMsg h dummy) = carryOfTop raw h :=
  congrArg (carryAt raw) (cleanTab_spliceMsg h dummy)

variable (a : Adversary SignerLog.sub.sizes) (Q : Nat)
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
    (cleanEq : cleanTab h = cleanTab g) (wordsEq : observedWords a Q h = observedWords a Q g) :
    kernel a Q input raw h x = kernel a Q input raw g x := by
  have carryEq : carryOfTop raw h = carryOfTop raw g := congrArg (carryAt raw) cleanEq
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
#print axioms carry_shift
#print axioms carry_splice
#print axioms kernel_congr
#print axioms decoded
#print axioms flat
#print axioms seed_count
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
