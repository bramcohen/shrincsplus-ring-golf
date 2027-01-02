import Uniform2752NonceTrialPaid
import Uniform2752NonceStages

/-! Assemble ServiceInputs at marked places. See NonceRun2752.md. -/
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
variable {K V M : Type} (w : Trial K)
variable {A : Type}

theorem trialInputsFromWriter (d : RealData M A) (place : M → P) (inj : Function.Injective place)
    (atSign : M → Fin w.N) (md : MData V) (hid : History CappedWriter.size → V → Prop)
    (loc : Query → P) (records : ∀ p, RecordTests (place p))
    (coupling : Coupled programs w.sk w.h w.p w.tree w.x w.E w.N)
    (node : ∀ p, realSign w (atSign p).val)
    (number : ∀ p, (d.ord p).1.val = realOrdinal w (atSign p).val)
    (active : ∀ p u, u < (atSign p).val → w.Agree u → IsSign w.p w.tree w.x u → w.Active u)
    (write : ∀ p u, u < (atSign p).val → w.Agree u → w.Active u →
      IsSign w.p w.tree w.x u → w.Agree (u+1))
    (clear : ∀ p u, u < (atSign p).val → w.Agree u → freshAt w u → ¬ (records p).before u)
    (observe : ∀ p u, u < (atSign p).val → w.Agree u → freshAt w u →
      w.E u ∨ seedAt w u →
      Marker.middlePlace w.p w.tree w.x md hid loc u ≠ some (place p) →
      (records p).after u) :
    ServiceInputs d (trialService w place atSign md hid loc) place records where
  init := fun _ => rfl
  clear := clear
  classify := by
    intro p u lt ag fresh event
    exact or_iff_not_imp_left.mpr (observe p u lt ag fresh event)
  writer := fun p u lt ag sign =>
    write p u lt ag (active p u lt ag sign) sign
  coupled := fun p u lt => trialFresh w coupling (lt_trans lt (atSign p).isLt)
  other := fun _ _ _ => trialOther w
  apart := fun i => trialApart w i.val
  ordinal := by
    intro p q eq
    change atSign p = atSign q at eq
    exact Fin.ext ((number p).trans ((congrArg (fun i : Fin w.N => realOrdinal w i.val) eq).trans
      (number q).symm))
  padding := fun p ag => trialPaid w _ (node p) (ag _ le_rfl)
  middle := fun p u _ hit _ _ => readMiddle w place md hid loc inj p u hit

theorem trialInputs (d : RealData M A) (place : M → P) (inj : Function.Injective place)
    (atSign : M → Fin w.N) (md : MData V) (hid : History CappedWriter.size → V → Prop)
    (loc : Query → P) (records : ∀ p, RecordTests (place p))
    (coupling : Coupled programs w.sk w.h w.p w.tree w.x w.E w.N)
    (b : PanelData w)
    (node : ∀ p, realSign w (atSign p).val)
    (number : ∀ p, (d.ord p).1.val = realOrdinal w (atSign p).val)
    (active : ∀ p u, u < (atSign p).val → w.Agree u → IsSign w.p w.tree w.x u → w.Active u)
    (panel : ∀ p u, u < (atSign p).val → w.Agree u →
      ∀ m k es rel, Run w.p w.tree w.x u = ((Raw.sign m k,es),rel) → w.Prepared b es m rel)
    (clear : ∀ p u, u < (atSign p).val → w.Agree u → freshAt w u → ¬ (records p).before u)
    (observe : ∀ p u, u < (atSign p).val → w.Agree u → freshAt w u →
      w.E u ∨ seedAt w u →
      Marker.middlePlace w.p w.tree w.x md hid loc u ≠ some (place p) →
      (records p).after u) :
    ServiceInputs d (trialService w place atSign md hid loc) place records :=
  trialInputsFromWriter w d place inj atSign md hid loc records coupling node number active
    (fun p u lt ag act => trialWriter w b ag act (panel p u lt ag)) clear observe

#print axioms trialInputsFromWriter
#print axioms trialInputs
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
