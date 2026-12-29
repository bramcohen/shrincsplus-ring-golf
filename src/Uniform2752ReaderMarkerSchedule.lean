import Uniform2752ReaderMarkerWalk

/-! Use the real sign schedule to select reached blocks of the
serviced run. Only blocks consisting entirely of serviced stars
can contribute to the embedding. -/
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
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

structure Schedule (N : ℕ) where
  active : Sign → Prop
  start : Sign → ℕ
  fits : ∀ r, active r → start r + 3115008 ≤ N
  ordered : ∀ r s, active r → active s → r < s → start r + 3115008 ≤ start s

variable {sz : Sizes} {K V P : Type} {N : ℕ}
    (pg : Programs sz) (sk : SecretKey) (h : Hash)
    (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)
    (md : MData V) (hid : History sz → V → Prop) (place : Query → P) (d : Schedule N)

def serviced : Slots P N where
  mid i := middlePlace p t x md hid place i.val
  star i := Star p t x i.val
  reached r := d.active r ∧ ∀ i : Fin N, d.start r ≤ i.val →
    i.val < d.start r + 3115008 → Star p t x i.val
  start := d.start
  fits r hr := d.fits r hr.1
  ordered r s hr hs lt := d.ordered r s hr.1 hs.1 lt
  block _ hr := hr.2

theorem serviced_charge {a : P} {r : Sign} (active : d.active r)
    (only : OnlyMiddle pg sk h p t x md hid place a (d.start r + 3115008))
    (pad : RealBlock pg sk h p t (d.start r)) :
    (serviced p t x md hid place d).Hit a ∨ (serviced p t x md hid place d).reached r := by
  rcases block_or_hit pg sk h p t x md hid place (d.fits r active) only pad with hit | block
  · exact .inl hit
  · exact .inr ⟨active,block⟩

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Marker
