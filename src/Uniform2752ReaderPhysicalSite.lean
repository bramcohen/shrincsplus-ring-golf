import Uniform2752ReaderPhysicalGates
import Uniform2752PlayerGuards

/-! ReaderPlacementDesign2752 §3. The all-sites plan and the replayed
families refer to the same annotated prefix. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame DigTab)
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.ReaderService
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000
attribute [local irreducible] frame

namespace Data
variable {sz : Sizes} {V : Type} (d : Data sz V) (p : SitePlan sz)

def plan : SitePlan sz :=
  Gated.attach d.gates {p with base := {p.base with siteOK := fun _ _ => True}}

theorem clean : (d.plan p).Clean := Gated.clean d.gates d.clear

variable (H : DigTab) (o : Message → Lookup)

abbrev layer := (d.plan p).layer H o
abbrev fs := Gated.families d.gates o

theorem all_sites : AllSites (d.layer p H o) := fun _ _ => True.intro

theorem hb : (d.layer p H o).bg = (d.plan p).sheet.background H := rfl

theorem ho : (d.layer p H o).other =
    gateOther (d.fs o) ((d.plan p).sheet.background H) :=
  Gated.other d.gates {p with base := {p.base with siteOK := fun _ _ => True}} H o

theorem grant : (d.layer p H o).grant = fun _ _ _ => false := rfl

theorem panel : (d.plan p).sheet.desk.panel.schemaAt H o = schema (d.layer p H o) :=
  (d.plan p).layer_eq (d.clean p) H o

private def shadow (d : Deep sz Empty) : Deep (enlarged sz) Empty where
  siteOK := d.siteOK
  avail _ _ := false
  U := d.U
  D := d.D
  bg := d.bg
  other _ _ _ := none
  grant _ _ _ := false
  sign _ _ _ := none

theorem gd : GateDisj (d.fs o) (d.layer p H o) :=
  gate_disj4 d.U d.R d.Q d.avail d.M d.hid d.selected d.fixedIn d.different d.unique
    d.physical (shadow (d.layer p H o)) (recorded_shape d.Q d.M d.rawR)
    (upper_shape d.domain d.rawU)

end Data
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
