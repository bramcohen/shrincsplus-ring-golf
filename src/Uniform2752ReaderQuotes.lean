import Uniform2752ReaderEmpty
import Uniform2752ReaderBids

/-! Quote an action from the decoded log. The cap follows for every
possible snapshot, even away from the physical trajectory. -/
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
set_option maxHeartbeats 1800000
attribute [local irreducible] frame
variable {sz : Sizes} {K : Type}

def Priced (c : Proposal sz K) : Prop :=
  ∀ es rel r, FitsRow (c es rel r).row (c es rel r).target

theorem Priced.seed {c : Proposal sz K} (h : Priced c) : Priced (seedBid c) := by
  intro es rel r
  unfold seedBid
  split
  · exact FitsRow.empty 6
  · exact h _ _ _

theorem Priced.all {c : Proposal sz K} (h : Priced c) (j : Query) (s : Snapshot sz K) :
    FitsRow (proposed j c s).row (proposed j c s).target := by
  rcases s with _ | ⟨⟨t, es⟩, rel⟩
  · exact FitsRow.empty 11
  cases t with
  | done | sign => exact FitsRow.empty 0
  | ask r k =>
    rw [proposed]
    split_ifs
    · exact FitsRow.empty 0
    · exact FitsRow.empty 6
    · exact FitsRow.empty 0
    · exact h _ _ _

namespace Desk
variable (p : Desk sz) (chooseAction : List (Entry sz) → Query → Action)

def withActions : Desk sz := {p with bid := fun es r => (chooseAction es r).bid}

theorem same_panel : (p.withActions chooseAction).panel = p.panel := rfl

theorem priced : Priced (p.withActions chooseAction).quote := by
  intro es rel r
  exact (chooseAction (es.map unpackEntry) r).fits

theorem read_action (o : Message → Lookup) (b : BitVec 256)
    (es : History sz) (rel : Empty × Coord → Bool)
    (r : Query) (form : ¬ Form r) (pad : r ≠ padding)
    (plain : frame r = none) (fresh : cached r es = none)
    (k : BitVec 256 → Raw (enlarged sz) Bool) :
    proposed padding (seedBid (p.withActions chooseAction).quote)
        (some ((Raw.ask r k, history o b es), rel)) =
      (chooseAction (es.map (annotate o)) r).bid := by
  rw [other_bid o b _ es rel r form pad plain fresh k]
  simp only [quote, unpack_record, withActions]

end Desk
end
end Uniform2754.Compiler.Tape.ReaderService
