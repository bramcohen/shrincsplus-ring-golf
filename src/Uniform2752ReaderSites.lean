import Uniform2752ReaderSheet
import Uniform2752CoupledDeepRule

/-! Resolve a physical panel into a deep service. Only the current
background word depends on the framed selector and option table. Deep
availability and the other families read the annotated prefix. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame FibTab DigTab)
open Outer.Joint.ExtMeterB.Seed
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
attribute [local irreducible] frame
open ShrincsGolfCandidate.S2795.Wire

structure SitePlan (sz : Sizes) where
  base : Deep sz Empty
  selector : FibTab
  available : List (Entry sz) → Loc → Bool
  payload : List (Entry sz) → Message → Lookup → Option (Signature sz)
  other : List (Entry sz) → Query → BitVec 256 → Option (BitVec 256)
  bid : List (Entry sz) → Query → Bid

namespace SitePlan
variable {sz : Sizes} (s : SitePlan sz)

def test (es : List (Entry sz)) : Deep sz Empty :=
  {s.base with avail := fun _ => s.available es}

def word (es : List (Entry sz)) (r : Query) (w : BitVec 256) :=
  match deepAt s.base r with
  | some cell => deepRule (s.test es) [] cell
  | none => if Form r then some w else s.other es r w

def sheet : Sheet sz := ⟨s.base.bg, s.selector, s.payload, s.word, s.bid⟩

def layer (H : DigTab) (o : Message → Lookup) : Deep sz Empty :=
  {s.base with
    avail := fun es => s.available (es.map (annotate o))
    bg := s.sheet.background H
    other := fun es r _ => s.other (es.map (annotate o)) r (s.sheet.background H r)
    grant := fun _ _ _ => false
    sign := fun es m _ => s.payload (es.map (annotate o)) m (o m)}

theorem deep_low {r : Query} {cell : DCell} (h : deepAt s.base r = some cell) :
    r.2.toNat % 256 = 231 := by
  have hx := (deepAt_some s.base h).2.2
  rw [← hx, cellVal, Bottom.test_layout]
  omega

theorem outside {r : Query} (h : frame r ≠ none ∨ r = padding) :
    deepAt s.base r = none := by
  cases e : deepAt s.base r with
  | none => rfl
  | some cell =>
    have low := s.deep_low e
    exfalso
    rcases h with hf | rfl
    · apply hf
      apply Alias29.Shortage.Replay.plain
      rw [qLow_eq]
      have mod : r.2.toNat % 65536 % 256 = r.2.toNat % 256 := Nat.mod_mod_of_dvd _ (by norm_num)
      omega
    · exact (by decide +kernel : padding.2.toNat % 256 ≠ 231) low

def Clean : Prop := ∀ es r w, frame r ≠ none ∨ r = padding → s.other es r w = some w

theorem background_only (h : s.Clean) : s.sheet.BackgroundOnly := by
  intro es r w hr
  change s.word es r w = some w
  rw [word, s.outside hr]
  simp [h es r w hr]

theorem layer_rule (H : DigTab) (o : Message → Lookup) (es : History sz)
    (r : Query) (v : View (Empty × Coord)) :
    rule (s.layer H o) es r v =
      s.word (es.map (annotate o)) r (s.sheet.background H r) := by
  have site : deepAt (s.layer H o) r = deepAt s.base r := rfl
  rw [rule, word, site]
  cases deepAt s.base r <;> rfl

theorem layer_eq (h : s.Clean) (H : DigTab) (o : Message → Lookup) :
    s.sheet.desk.panel.schemaAt H o = schema (s.layer H o) := by
  rw [s.sheet.specialized (s.background_only h)]
  have ans : rule (s.layer H o) = (s.sheet.resolved H o).rule :=
    funext fun es => funext fun r => funext fun v => s.layer_rule H o es r v
  rw [schema, ans]
  rfl

end SitePlan
end
end Uniform2754.Compiler.Tape.ReaderService
