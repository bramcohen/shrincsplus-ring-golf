import Uniform2752NonceVisibleChoice

/-! NonceVisibleDesk2752. -/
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

open Channel Channel.Live
namespace VisibleDesk
variable {sz : Sizes} {B I : Type} {n : ℕ}

structure Copy (sz : Sizes) (B : Type) (n : ℕ) where
  tag : B
  tree : Raw sz Bool
  ordinary : Schema sz Empty
  tape : Tp n
  digest : DigTab
  lookup : Message → Lookup

def emptyView : View (Empty × Coord) := fun _ => none

namespace Copy
variable (c : Copy sz B n)

abbrev source := c.ordinary.service c.tape
abbrev target (p : Desk sz) := (p.panel.schemaAt c.digest c.lookup).service c.tape
abbrev entries (es : History sz) := es.map (annotate c.lookup)
abbrev path := Run c.source c.tree Desk.labels

def Signs (es : History sz) (m : Message) : Prop :=
  ∃ j < n, ∃ k rel, c.path j = ((Raw.sign m k,es),rel)

def Fresh (es : History sz) (q : Query) : Prop :=
  cached q es = none ∧ ∃ j < n, ∃ k rel, c.path j = ((Raw.ask q k,es),rel)

abbrev payload (es : History sz) (m : Message) := c.source.sign es m emptyView
abbrev answer (es : History sz) (q : Query) := c.source.answer es q emptyView

structure Matches (p : Desk sz) : Prop where
  sign : ∀ es m, c.Signs es m → (c.target p).sign es m emptyView = c.payload es m
  fresh : ∀ es q, c.Fresh es q → (c.target p).answer es q emptyView = c.answer es q

theorem sign_eq (p : Desk sz) (es : History sz) (m : Message) :
    (c.target p).sign es m emptyView = p.payload (c.entries es) m (c.lookup m) :=
  p.sign_history c.lookup es m emptyView

theorem word_eq (p : Desk sz) (es : History sz) (q : Query)
    (fr : frame q = none) (np : q ≠ padding) :
    (c.target p).answer es q emptyView =
      (p.partialWord (c.entries es) q).getD (tapeAt c.tape es) := by
  simp only [target, Schema.service, Panel.schemaAt, Panel.schemaFor, fr,
    if_neg np, p.answer_history, entries]

theorem pad_eq (p : Desk sz) (es : History sz) :
    (c.target p).answer es padding emptyView = p.back := by
  simp only [target, Schema.service, Panel.schemaAt, Panel.schemaFor, padding_unframed,
    if_pos rfl, Option.getD_some]

theorem frame_eq (p : Desk sz) (es : History sz) (q : Query)
    {l} (fr : frame q = some l) :
    (c.target p).answer es q emptyView = p.selector (l,c.digest l) := by
  simp only [target, Schema.service, Panel.schemaAt, Panel.schemaFor, fr, Option.getD_some]

#print axioms sign_eq
#print axioms word_eq
#print axioms pad_eq
#print axioms frame_eq
end Copy

end VisibleDesk
end
end Uniform2754.Compiler.Tape.ReaderService
