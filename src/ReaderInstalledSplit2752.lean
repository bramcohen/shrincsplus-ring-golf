import ReaderInstalledWriter2752
import Uniform2752NonceTrialService

/-! Banked consumers for the clear trial and the active prefix. ReaderInstalledProducer2752 §7. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open _root_.Alias29.U2752.LogCap.BootProof (physicalBootGoal)
variable {K V M A : Type} (w : Trial K)

def PanelAt (b : PanelData w) (es : History CappedWriter.size) (m : Message)
    (rel : K × Coord → Bool) : Prop :=
  ∃ pair tree, ∃ d : w.InstalledAt b m pair tree, w.FieldsAtReturn b es m rel d.plan

theorem splitInstalled (b : PanelData w)
    (input : ∀ i < w.N, w.Clear → w.Agree i →
      ∀ m k es rel, Run w.p w.tree w.x i = ((Raw.sign m k,es),rel) →
        PanelAt w b es m rel) :
    SignSplitKG programs w.sk w.h w.p w.tree w.x (fun _ => 1) w.Keep w.E
      (ILaunch programs w.sk w.h w.p w.tree w.x w.N w.E w.Active w.Fits) False w.N := by
  apply w.splitB b physicalBootGoal
  intro i hi clear ag m k es rel node
  obtain ⟨pair,tree,d,f⟩ := input i hi clear ag m k es rel node
  exact w.preparedB b es m rel d f

theorem trialInputsB (d : RealData M A) (place : M → P) (inj : Function.Injective place)
    (atSign : M → Fin w.N) (md : MData V) (hid : History CappedWriter.size → V → Prop)
    (loc : Query → P) (records : ∀ p, RecordTests (place p))
    (coupling : Coupled programs w.sk w.h w.p w.tree w.x w.E w.N)
    (b : PanelData w)
    (node : ∀ p, realSign w (atSign p).val)
    (number : ∀ p, (d.ord p).1.val = realOrdinal w (atSign p).val)
    (active : ∀ p u, u < (atSign p).val → w.Agree u → IsSign w.p w.tree w.x u → w.Active u)
    (panel : ∀ p u, u < (atSign p).val → w.Agree u →
      ∀ m k es rel, Run w.p w.tree w.x u = ((Raw.sign m k,es),rel) → PanelAt w b es m rel)
    (clear : ∀ p u, u < (atSign p).val → w.Agree u → freshAt w u → ¬ (records p).before u)
    (observe : ∀ p u, u < (atSign p).val → w.Agree u → freshAt w u →
      w.E u ∨ seedAt w u →
      Marker.middlePlace w.p w.tree w.x md hid loc u ≠ some (place p) →
      (records p).after u) :
    ServiceInputs d (trialService w place atSign md hid loc) place records :=
  trialInputsFromWriter w d place inj atSign md hid loc records coupling node number active
    (fun p u lt ag act => trialWriterB w b ag act (panel p u lt ag)) clear observe

#print axioms splitInstalled
#print axioms trialInputsB
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
