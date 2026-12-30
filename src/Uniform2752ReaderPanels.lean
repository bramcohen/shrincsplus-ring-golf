import Uniform2752ReaderEmpty
import Uniform2752ReaderPhysical
import Uniform2752ReaderCalm

/-! The empty-coordinate reader at the actual submission size. Each
supported tag selects the quiet scan, player coins, public key, and
annotated physical desk before the reader samples the two tables. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752 (images2752)
open _root_.Alias29.Contest (machinePrograms)
open Strong2754.Physical (decoderP)
open ReaderService
open Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Alias29.U2754.DigestP (Carry)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind)
attribute [local irreducible] frame

def quietScan (t : Carry point2752) : Scan where
  t := t
  oth := pure false
  other := by
    rw [expectedValue_pure]
    simp [ind]

structure ReaderLeaf where
  carry : Carry point2752
  coins : Coins
  pk : ShrincsGolf.PublicKey
  desk : Desk images2752.sizes

def ReaderLeaf.physical (p : ReaderLeaf) : PhysicalTag images2752.sizes Empty where
  v := quietScan p.carry
  quiet := rfl
  panel := p.desk.panel
  x := Desk.labels
  cls := p.desk.classifier
  coins := p.coins
  pk := p.pk

variable {Z : Type} [Fintype Z] (D : Finset ShrincsGolf.Query)
    (T : Tags (RawTable × Experiment.Seed D) Z) (leaf : T.B → ReaderLeaf)

def panels (b : T.B) : PhysicalTag images2752.sizes Empty := (leaf b).physical

theorem panels_cls (b : T.B) :
    (panels D T leaf b).cls = fun _ => seedBid (leaf b).desk.quote := rfl

theorem panels_grant (b : T.B) :
    (panels D T leaf b).panel.grant = fun _ _ _ => false := rfl

theorem panels_service (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ) (b₀ b : T.B) :
    ∃ s, (slots T a Q (panels D T leaf) b₀ (some b)).service = some s ∧ s.Four ∧ s.Calm := by
  let p := panels D T leaf b
  let pg := machinePrograms images2752
  refine ⟨p.tag pg a (Q-2), rfl, ?_, p.calm pg a⟩
  obtain ⟨s, e, h⟩ := p.paid pg a (Q-2)
  change some (p.tag pg a (Q-2)) = some s at e
  rw [Option.some.inj e]
  exact h

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
