import Uniform2752ReaderGated
import Uniform2752ReaderDeepBid
import Uniform2752ReaderMarked
import Uniform2752ReaderNonce

/-! One priority list for the physical gate desk and its charges.
Free status is computed from the same family used to answer. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open _root_.Alias29.U2752.Verifier.Leaf (Packet)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame FibTab DigTab)
open Outer.Joint.ExtMeterB.Seed
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
attribute [local irreducible] frame

structure Board (sz : Sizes) where
  base : Deep sz Empty
  selector : FibTab
  available : List (Entry sz) → Loc → Bool
  payload : List (Entry sz) → Message → Lookup → Option (Signature sz)
  count : ℕ
  gates : Fin count → Family (enlarged sz) Empty
  single : List (Entry sz) → GCell gates → Single
  site : Packet → Prop
  tip : List (Entry sz) → Query → Option ℕ
  pk : PublicKey

namespace Board
variable {sz : Sizes} (b : Board sz)

def plan : SitePlan sz where
  base := b.base
  selector := b.selector
  available := b.available
  payload := b.payload
  other := Gated.answer b.gates
  bid _ _ := silentBid 0

def ordinary (es : List (Entry sz)) (q : Query) : Action :=
  match deepAt b.base q with
  | some c => b.plan.deepQuote es c
  | none =>
    match gateAt b.gates q with
    | none => .skip
    | some g => ((b.single es g).marked (FreeGate b.gates q)).action

def route : Route sz :=
  PacketLinks.physical (FreeGate b.gates) b.site b.tip b.pk.toNat b.ordinary

def desk := b.plan.sheet.desk.withActions b.route.quote

theorem same_panel : b.desk.panel = b.plan.sheet.desk.panel := rfl

theorem decoded (h : Gated.Clear b.gates) (H : DigTab) (o : Message → Lookup) :
    b.desk.panel.schemaAt H o = schema (b.plan.layer H o) :=
  Gated.panel b.gates b.plan h H o

variable (es : List (Entry sz)) (q : Query)

theorem deep {c : DCell} (found : deepAt b.base q = some c)
    (o : Message → Lookup) (gd : GateDisj (Gated.families b.gates o) b.base) :
    b.route.quote es q = b.plan.deepQuote es c := by
  have notFree : ¬ FreeGate b.gates q := by
    intro h
    obtain ⟨g,e,_⟩ := (Gated.free b.gates o q).mpr h
    have bad := (gd q g e).1
    rw [found] at bad
    cases bad
  have hs := b.route.restricted q (FreeGate b.gates) (PacketLinks.starts b.site)
    (PacketLinks.finishes b.site) rfl notFree
  refine b.route.ordinary_quote es q hs ?_ (b.plan.deep_tick es c)
  change b.ordinary es q = _
  rw [ordinary, found]

theorem gate {g : GCell b.gates} (outside : deepAt b.base q = none)
    (found : gateAt b.gates q = some g) (hs : b.route.stage q = .other) :
    b.route.quote es q = ((b.single es g).marked (FreeGate b.gates q)).action := by
  refine b.route.ordinary_quote es q hs ?_ (Single.tick _)
  change b.ordinary es q = _
  simp only [ordinary, outside, found]

theorem missed (outside : deepAt b.base q = none) (miss : gateAt b.gates q = none) :
    b.route.quote es q = .skip := by
  have nf : ¬ FreeGate b.gates q := by
    rintro ⟨g,e,_⟩
    rw [miss] at e
    cases e
  have hs := b.route.restricted q (FreeGate b.gates) (PacketLinks.starts b.site)
    (PacketLinks.finishes b.site) rfl nf
  refine b.route.ordinary_quote es q hs ?_ rfl
  change b.ordinary es q = _
  simp only [ordinary, outside, miss]

end Board
end
end Uniform2754.Compiler.Tape.ReaderService
