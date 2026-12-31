import Uniform2754HighSourceJointFuture
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch Deck Finset
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
inductive Seat where
 | A | B | C
def atSeat {α : Type} (m : α × α × α) : Seat → α
 | .A => m.1 | .B => m.2.1 | .C => m.2.2
variable {s : Shape} {f : FrameOf} {k : Fin 3} {t : ℕ} (P : Prefix s f k t)
def prep := atSeat (P.A,P.B,P.C)
def atStop (a : Seat) : Stop → Ticket → Prop
 | none => prep P a
 | some (d,r) => pin k t d r (prep P a)
structure Plan (t : ℕ) where
 stop : Stop
 rel : Release
 time : ∀ d r, stop=some (d,r) → rel.time.val=t+d
 enough : t+2≤rel.time.val
def shown (k : Fin 3) (u : Plan t) (a : Ticket) : Option Trace :=
 u.stop.map fun _ => observe u.rel k a
def fresh (u : Plan t) (a : Ticket) : Option Trace :=
 u.stop.map fun p => readFrom u.rel p.2 a
def keeps := ∀ (u : Plan t) (a : Seat) (x y : Ticket),
    known u.rel.time u.rel.cut x y → (prep P a x ↔ prep P a y)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
