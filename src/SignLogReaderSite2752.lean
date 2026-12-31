import SignLogReaderGrid2752
import Uniform2752ReaderSites

/-! One placed layer supplies the sign service and the framed selector.
See SignLogReaderJoint2752 §§1–2 and placed background. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.LogStep
open ShrincsGolf
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection
  (msg frame frame_msg Dig Starts DigTab opening)
open ReaderService
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
attribute [local irreducible] frame msg

variable {sz : Sizes} {V Ω : Type} {Q : Nat}
  (Δ : Ω → Deep sz Empty) (d : Ω → Tp (Q-4)) (t : Ω → Raw sz Bool)
  (x : Ω → Empty × Coord → Label)
  (G : Ω → Fin (2^128) → Fin (2^128) → ReaderGateP sz Empty V)
  (ω : Ω) (s : SitePlan sz) (D : Dig) (r : Starts) (H : DigTab)
  (layer : Δ ω = s.layer H (opening D r H))

include layer in
theorem siteService (clean : s.Clean) (e : Tape Q) (tape : d ω = Panel.suffix e) :
    (s.sheet.desk.panel.schemaAt H (opening D r H)).service (Panel.suffix e) =
    gridServiceP Δ d ω := by
  rw [gridServiceP,layer,tape,s.layer_eq clean]

include layer in
theorem siteWord (a b : Fin (2^128)) (hd : (G ω a b).Δ = Δ ω)
    (hk : (G ω a b).sk = key a b) (u : Short2755.Primary.RootGame.Counter92.Salt)
    (m : Message) (hr : msg u m ∉ (G ω a b).R.cells) (hu : msg u m ∉ (G ω a b).U.cells) :
    gridDestP Δ d t x G ω a b (msg u m) = s.selector ((u,m),H (u,m)) := by
  rw [gridWord Δ d t x G ω a b hd hk u m hr hu,layer]
  change s.sheet.background H (msg u m) = _
  rw [Sheet.background,Sheet.backgroundFor,frame_msg]
  rfl

theorem sitePayload (es : History sz) (m : Message) (ticket : Lookup) (v : View (Empty × Coord)) :
    s.sheet.desk.panel.payload (es.map (ReaderService.record (opening D r H))) m v ticket =
    s.payload (es.map (annotate (opening D r H))) m ticket := by
  simp only [Desk.panel,unpack_record]
  rfl

#print axioms siteService
#print axioms siteWord
#print axioms sitePayload
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.LogStep
