import Uniform2754HighSourceJointFresh
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch Deck Paths Finset
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 12000
structure Trace where
 site : Fin 47 → Site
 dir : Fin 46 → Bool
 rank : Fin 44 → ℕ
 last : GuardWord
variable (r : Release)
def readFrom (z : Site) (x : Ticket) : Trace :=
 ⟨fun j => walk z x r.time.val (j.val-r.time.val),
   fun j => if r.time≤j then Event.turn x j.val else false,
   fun j => if r.time.val≤j.val then Event.digits x j.val else 0,Event.last x⟩
def observe (k : Fin 3) (a : Ticket) : Trace :=
 ⟨fun j => (Event.path k a).site (max j.val r.time.val),
   fun j => if r.time≤j then Event.turn a j.val else false,
   fun j => if r.time.val≤j.val then Event.digits a j.val else 0,Event.last a⟩
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
