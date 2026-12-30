import Uniform2752ReaderSeedBid

/-! An empty coordinate set. Every physical operation uses the same
decoded issue log. A current issue also receives its own lookup, even
when the eventual payload is absent. -/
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

inductive Entry (sz : Sizes) where
  | read (q : Query) (word : BitVec 256)
  | issue (m : Message) (ticket : Lookup) (payload : Option (Signature sz))

variable {sz : Sizes}

def unpackEntry : Event (enlarged sz) → Entry sz
  | .read q w => .read q w
  | .issue m a => .issue m (decode (sz := sz) a).1 (decode (sz := sz) a).2

def annotate (o : Message → Lookup) : Event sz → Entry sz
  | .read q w => .read q w
  | .issue m a => .issue m (o m) a

theorem unpack_record (o : Message → Lookup) (es : History sz) :
    (es.map (record o)).map (unpackEntry (sz := sz)) = es.map (annotate o) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro e _
  cases e <;> simp [record, unpackEntry, annotate, decode_encode]

structure Desk (sz : Sizes) where
  back : BitVec 256
  selector : FibTab
  payload : List (Entry sz) → Message → Lookup → Option (Signature sz)
  partialWord : List (Entry sz) → Query → Option (BitVec 256)
  bid : List (Entry sz) → Query → Bid

namespace Desk
variable (p : Desk sz)

def panel : Panel sz Empty where
  back := p.back
  selector := p.selector
  grant _ _ _ := false
  payload es m _ := p.payload (es.map unpackEntry) m
  rule es r _ := p.partialWord (es.map unpackEntry) r

def labels : Empty × Coord → Uniform2754.Menu.Label := fun x => x.1.elim

def quote : Proposal (enlarged sz) Empty :=
  fun es _ r => p.bid (es.map unpackEntry) r

def classifier : Classifier (enlarged sz) Empty := fun _ => seedBid p.quote

theorem quote_history (o : Message → Lookup) (b : BitVec 256) (es : History sz) (balance : ℕ)
    (rel : Empty × Coord → Bool) (r : Query) (h : ¬ Form r) :
    p.classifier balance (history o b es) rel r = p.bid (es.map (annotate o)) r := by
  simp only [classifier, seedBid, if_neg h, Panel.strip_history, quote, unpack_record]

theorem answer_history (o : Message → Lookup) (es : History sz) (r : Query)
    (v : View (Empty × Coord)) :
    p.panel.rule (es.map (record o)) r v = p.partialWord (es.map (annotate o)) r := by
  simp only [panel, unpack_record]

theorem sign_history (o : Message → Lookup) (es : History sz) (m : Message)
    (v : View (Empty × Coord)) :
    p.panel.payload (es.map (record o)) m v (o m) =
      p.payload (es.map (annotate o)) m (o m) := by
  simp only [panel, unpack_record]

end Desk
end
end Uniform2754.Compiler.Tape.ReaderService
