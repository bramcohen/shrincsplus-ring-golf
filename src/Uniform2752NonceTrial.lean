import ReaderWriterActive2752
import Uniform2752ReaderMarkerQuery
import Uniform2752NonceInputs

/-! ServiceData on the padded installed walk. See NonceRun2752.md. -/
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

def freshAt (u : ℕ) : Prop :=
  ∃ q es, Ask w.p w.tree w.x u q es ∧ cached q es = none

def seedAt (u : ℕ) : Prop :=
  ∃ q es, Ask w.p w.tree w.x u q es ∧ cached q es = none ∧ Gen w.sk q

def markOf (place : M → P) (a : Option P) : Option M :=
  if h : ∃ p, a = some (place p) then some h.choose else none

theorem markOf_spec {place : M → P} (inj : Function.Injective place) (p : M) :
    markOf place (some (place p)) = some p := by
  have h : ∃ q, some (place p) = some (place q) := ⟨p,rfl⟩
  rw [markOf,dif_pos h]
  exact congrArg some (inj (Option.some.inj h.choose_spec).symm)

variable (place : M → P) (atSign : M → Fin w.N) (md : MData V)
    (hid : History CappedWriter.size → V → Prop) (loc : Query → P)

def trialService : ServiceData M w.N where
  star := fun i => Star w.p w.tree w.x i.val
  sign := fun i => IsSign w.p w.tree w.x i.val
  mid := fun i => Mid w.p w.tree w.x md hid i.val
  decode := fun i => markOf place (Marker.middlePlace w.p w.tree w.x md hid loc i.val)
  atSign := atSign
  agree := fun _ => w.Agree
  isSign := fun _ => IsSign w.p w.tree w.x
  fresh := fun _ => freshAt w
  input := fun _ u => w.E u ∨ seedAt w u
  hit := fun p u => Marker.middlePlace w.p w.tree w.x md hid loc u = some (place p)

theorem readMiddle (inj : Function.Injective place) (p : M) (u : ℕ)
    (hit : Marker.middlePlace w.p w.tree w.x md hid loc u = some (place p)) :
    Mid w.p w.tree w.x md hid u ∧
      markOf place (Marker.middlePlace w.p w.tree w.x md hid loc u) = some p := by
  refine ⟨?_,by rw [hit,markOf_spec inj]⟩
  by_contra no
  rw [Marker.middlePlace,dif_neg no] at hit
  cases hit

#print axioms markOf_spec
#print axioms readMiddle
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
