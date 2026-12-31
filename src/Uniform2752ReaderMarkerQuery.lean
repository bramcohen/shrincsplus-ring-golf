import Uniform2752PlayerResidual
import Uniform2752ReaderMarkerTotal

/-! Count only the actual middle and star slots of PlayerResidual.
A single slot has at most one decoded place. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Marker
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Channel Channel.Live
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open _root_.Alias29.Contest
open scoped Classical
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {sz : Sizes} {K V P : Type}
    (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)
    (md : MData V) (hid : History sz → V → Prop) (place : Query → P)

def middlePlace (i : ℕ) : Option P :=
  if h : Mid p t x md hid i then some (place (Classical.choose h)) else none

theorem middle_identified {i : ℕ} {q : Query} {es : History sz}
    (ask : Ask p t x i q es) (hit : Mid p t x md hid i) :
    middlePlace p t x md hid place i = some (place q) := by
  rw [middlePlace,dif_pos hit]
  obtain ⟨k,rel,e⟩ := ask
  obtain ⟨_,_,⟨k',rel',e'⟩,_⟩ := Classical.choose_spec hit
  rw [e] at e'
  have eq : q = Classical.choose hit := by
    have a := congrArg (fun z => z.1.1) e'
    exact (Raw.ask.inj a).1
  rw [eq]

theorem middle_count (N : ℕ) {live : Prop} (hl : live) :
    (∑ i : Fin N, ind (middlePlace p t x md hid place i.val ≠ none)) =
      middleCount p t x md hid live N := by
  unfold middleCount
  refine sum_congr rfl fun i _ => ?_
  by_cases e : Mid p t x md hid i.val <;> simp [middlePlace,e,hl]

theorem star_count (N : ℕ) {live : Prop} (hl : live) :
    (∑ i : Fin N, ind (Star p t x i.val)) = starCount p t x live N := by
  simp [starCount,hl]

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Marker
