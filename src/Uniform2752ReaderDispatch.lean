import Uniform2752ReaderHits
import Uniform2752ReaderQuotes
import Uniform2752ReaderFee

/-! Nonlinked actions and their actual first-read prices. Each of
these actions costs exactly one clock tick. A deep quote can be
inserted before them at addresses excluded by the free set. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Outer.Joint.ExtMeterB.Seed
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
attribute [local irreducible] frame
variable {sz : Sizes}

inductive Single where
  | skip
  | middle (live : Bool) (target : Option ℕ)
  | quarter (live : Bool) (target : Option ℕ)
  | owner (target : Option ℕ)
  | join (target : Option ℕ)
  | judge (target : Option DrawTarget)
  | chain (target : Option ℕ)
  | start (target : Option ℕ)

def Single.action : Single → Action
  | .skip => .skip
  | .middle l t => .middle l t
  | .quarter l t => .ordinary l t
  | .owner t => .owner t
  | .join t => .join t
  | .judge t => .judge t
  | .chain t => .chain t
  | .start t => .start t

theorem Single.tick (x : Single) : x.action.bid.rate.k = 1 := by
  cases x with
  | middle l _ | quarter l _ => cases l <;> rfl
  | _ => rfl

namespace Route

variable (s : Route sz) (es : List (Entry sz)) (q : Query)

theorem ordinary_quote {a : Action} (other : s.stage q = .other)
    (pick : s.ordinary es q = a) (tick : a.bid.rate.k = 1) :
    s.quote es q = a := by
  rw [quote, other]
  dsimp only
  rw [pick, if_pos (le_of_eq tick)]

theorem restricted (free start finish : Query → Prop)
    (hs : s.stage = PacketLinks.stage free start finish) (exclude : ¬ free q) :
    s.stage q = .other := by
  rw [hs]
  unfold PacketLinks.stage PacketLinks.stageBy
  rw [if_neg exclude]

theorem proposed_at (p : Desk sz) (o : Message → Lookup) (b : BitVec 256)
    (hist : History sz) (rel : Empty × Coord → Bool)
    (plain : Plain q) (fresh : cached q hist = none)
    (k : BitVec 256 → Raw (enlarged sz) Bool) :
    proposed padding (seedBid (p.withActions s.quote).quote)
        (some ((Raw.ask q k, history o b hist), rel)) =
      (s.quote (hist.map (annotate o)) q).bid :=
  p.read_action s.quote o b hist rel q plain.2.2 plain.2.1 plain.1 fresh k

end Route
end
end Uniform2754.Compiler.Tape.ReaderService
