import Uniform2752ReaderPhysicalSite
import Uniform2752ReaderGenuineSeed

/-! ReaderPlacementDesign2752 §4. Assemble the installed records
and identify the free coordinates before using any probability law. -/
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
open Alias29.U2752.Coupled (Cells fillFree)

namespace Data
variable {sz : Sizes} {V : Type} (d : Data sz V) (p : SitePlan sz)
    (H : DigTab) (o : Message → Lookup) (sk : SecretKey) (I T : Query → BitVec 256)

abbrev bg := (d.plan p).sheet.background H
abbrev outside := placeT (d.fs o) (d.layer p H o) (d.bg p H) sk I
abbrev free := freeP (d.fs o) (d.layer p H o) sk

theorem hI : ∀ q, Gen sk q → d.outside p H o sk I q = I q :=
  genuine_word _ _ _ _ (d.gd p H o) I (d.all_sites p H o)

structure Installed : Prop where
  deep : Prescribed (d.layer p H o) T
  gates : TableWord (d.fs o) T
  rest : ∀ q, deepAt (d.layer p H o) q = none → gateAt (d.fs o) q = none →
    ¬ Gen sk q → T q = d.bg p H q
  genuine : ∀ q, Gen sk q → T q = I q

variable (a : d.Installed p H o sk I T)
include a in
theorem off_free : ∀ q, q ∉ d.free p H o sk → T q = d.outside p H o sk I q :=
  (place_fill_iff _ _ _ _ (d.gd p H o) I (d.hI p H o sk I) T).mp
    ⟨⟨a.deep, a.gates, a.rest⟩, a.genuine⟩

def placed : Placed (d.fs o) (d.layer p H o) (d.bg p H) sk I :=
  ⟨T, (place_fill_iff _ _ _ _ (d.gd p H o) I (d.hI p H o sk I) T).mpr
    (d.off_free p H o sk I T a)⟩

theorem coordinates :
    placeIndex _ _ _ _ (d.gd p H o) I (d.hI p H o sk I) (d.placed p H o sk I T a) =
      fun c => T c.val := rfl

include a in
theorem installed_read :
    T = fillFree (d.outside p H o sk I) (fun c : Cells (d.free p H o sk) => T c.val) :=
  placeIndex_read _ _ _ _ (d.gd p H o) I (d.hI p H o sk I) (d.placed p H o sk I T a)

end Data
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
