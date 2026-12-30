import Uniform2752ReaderTicket
import Uniform2752CoupledSchema

/-! A physical rule on annotated suffix histories. Selector, prescribed
partial rule, grants and payload are fixed before starts and options.
Specialization to the opening function is only for the replay. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame DigTab FibTab)
open Outer.Joint.ExtMeterB.Seed
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {sz : Sizes} {K : Type} {q : ℕ}

structure Panel (sz : Sizes) (K : Type) where
  back : BitVec 256
  selector : FibTab
  grant : History (enlarged sz) → Message → K × Coord → Bool
  payload : History (enlarged sz) → Message → View (K × Coord) → Lookup → Option (Signature sz)
  rule : History (enlarged sz) → Query → View (K × Coord) → Option (BitVec 256)

namespace Panel
variable (p : Panel sz K)
def strip {s : Sizes} (es : History s) := es.take (es.length - 4)

theorem strip_history (o : Message → Lookup) (b : BitVec 256) (es : History sz) :
    strip (history o b es) = es.map (record o) := by
  rw [strip, history_length, Nat.add_sub_cancel]
  unfold history
  induction es with
  | nil => rfl
  | cons a es ih =>
    simp only [List.length_cons, List.map_cons, List.cons_append, List.take_succ_cons, ih]

open Short2755.Primary.RootGame.Counter92 (Salt)

variable (fr : Query → Option (Salt × Message))

def baseFor : Channel (enlarged sz) (K × Coord) where
  grant es m := p.grant (strip es) m
  payload es m v a := encode (sz := sz) (a, p.payload (strip es) m v a)
  fiber _ r _ a := match fr r with
    | some l => p.selector (l,a)
    | none => 0
  other _ _ _ := 0

def partialAnswer (es : History (enlarged sz)) (r : Query) (v : View (K × Coord)) :=
  if r = padding then some p.back else p.rule (strip es) r v

def channelsFor (d : Tape q) := current (p.baseFor fr) p.partialAnswer d

abbrev base := p.baseFor frame

abbrev channels (d : Tape q) := p.channelsFor frame d

theorem timed : Timed (n := q) p.channels 0 := current_timed _ _

def schemaFor (H : DigTab) (o : Message → Lookup) : Schema sz K where
  grant es m := p.grant (es.map (record o)) m
  sign es m v := p.payload (es.map (record o)) m v (o m)
  rule es r v := match fr r with
    | some l => some (p.selector (l,H l))
    | none => if r = padding then some p.back else p.rule (es.map (record o)) r v

abbrev schemaAt := p.schemaFor frame

def suffix (d : Tape q) : Tp (q-4) :=
  fun i => BitVec.ofFin (d ⟨i.val + 4, by omega⟩)

theorem current_at (o : Message → Lookup) (es : History sz) (d : Tape q) :
    (if h : (history o p.back es).length < q then
      BitVec.ofFin (d ⟨(history o p.back es).length,h⟩) else 0) =
    tapeAt (suffix d) es := by
  unfold tapeAt
  split
  · next h =>
    have l : es.length < q-4 := by rw [history_length] at h; omega
    rw [dif_pos l]
    unfold suffix
    exact congrArg BitVec.ofFin (congrArg d (Fin.ext (history_length o p.back es)))
  · next h =>
    have l : ¬es.length < q-4 := by rw [history_length] at h; omega
    rw [dif_neg l]

private theorem initial (H : DigTab) (o : Message → Lookup) (d : Tape q)
    (r : Query) (hr : fr r = none) (he : r = padding) :
    ((p.channelsFor fr d).responding fr H o).answer [] r (fun _ => none) = p.back := by
  simp only [Channel.responding, hr, Channel.selected, channelsFor, current, partialAnswer,
    if_pos he, Option.getD_some]

private theorem again (H : DigTab) (o : Message → Lookup) (d : Tape q)
    (r : Query) (hr : fr r = none) (he : r = padding) (es : History sz) (v : View (K × Coord)) :
    ((p.schemaFor fr H o).service (suffix d)).answer es r v = p.back := by
  simp only [Schema.service, schemaFor, hr, if_pos he, Option.getD_some]

private theorem other (H : DigTab) (o : Message → Lookup) (d : Tape q)
    (es : History sz) (r : Query) (v : View (K × Coord)) (hr : r ≠ padding) :
    ((p.channelsFor fr d).responding fr H o).answer (history o p.back es) r v =
      ((p.schemaFor fr H o).service (suffix d)).answer es r v := by
  simp only [Channel.responding, Channel.selected, Schema.service, schemaFor]
  cases eq : fr r with
  | none =>
    simp only [channelsFor, current, partialAnswer, if_neg hr, strip_history, p.current_at]
  | some l =>
    simp only [channelsFor, current, baseFor, eq, Option.getD_some]

private theorem supply (H : DigTab) (o : Message → Lookup) (d : Tape q)
    (es : History sz) (m : Message) (v : View (K × Coord)) :
    ((p.channelsFor fr d).responding fr H o).sign (history o p.back es) m v =
      encode (sz := sz) (o m, ((p.schemaFor fr H o).service (suffix d)).sign es m v) := by
  change encode (sz := sz) (o m, p.payload (strip (history o p.back es)) m v (o m)) =
    encode (sz := sz) (o m, p.payload (es.map (record o)) m v (o m))
  exact congrArg (fun a => encode (sz := sz) (o m, p.payload a m v (o m)))
    (strip_history o p.back es)

theorem specializesFor (hf : fr padding = none) (H : DigTab) (o : Message → Lookup) (d : Tape q) :
    Specializes o p.back ((p.schemaFor fr H o).service (suffix d))
      ((p.channelsFor fr d).responding fr H o) where
  first := p.initial fr H o d padding hf rfl
  repeatPad := p.again fr H o d padding hf rfl
  others := p.other fr H o d
  grants es m := congrArg (fun a => p.grant a m) (strip_history o p.back es)
  signs := p.supply fr H o d

attribute [local irreducible] frame

theorem specializes (H : DigTab) (o : Message → Lookup) (d : Tape q) :
    Specializes o p.back ((p.schemaAt H o).service (suffix d))
      ((p.channels d).responding frame H o) :=
  p.specializesFor frame padding_unframed H o d

end Panel
end
end Uniform2754.Compiler.Tape.ReaderService
