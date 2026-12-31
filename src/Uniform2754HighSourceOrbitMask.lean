import Uniform2754HighSourceOrbitProducer
import Uniform2754HighSourceOrbitArchive
import Uniform2754HighSourceRule
import Uniform2754HighSourceTop
import Alias29ContactsDrawAll
import Alias29ContactsPairTier
import Alias29ContactsEvents
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
namespace PriorMask
variable {n : ℕ}
abbrev Test := Ticket → Prop
def passed (L : List Test) (b : Bucket n) := ∀ f ∈ L,∃ j,f (b j)
variable (k : Fin 3) (y : Ticket)
def send (t : ℕ) (a : Ticket) :=
 (Event.path k a).site (t+1)=Sibling (Event.path k y) t ∨
  (Sibling (Event.path k a) t=Sibling (Event.path k y) t ∧ Event.digits y t≤Event.digits a t)
def childHit (t : ℕ) (c : Bool) (a : Ticket) :=
 send k y t a ∨ Pair ((Event.path k a).site (t+1)) (step (Sibling (Event.path k y) t) c)
def tests (t : ℕ) :=
 if Event.width k * 2^(t+1) ≤ 1024 then [send k y t]
 else [childHit k y t false,childHit k y t true]
def allTests (t : ℕ) := (List.range t).flatMap (tests k y)
def directHere (b : Bucket n) (t : ℕ) :=
 Direct (Event.tapes k b) (Event.path k y) (Event.digits ∘ b) (Event.digits y) t
end PriorMask
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 17000
variable {n : ℕ} (k : Fin 3) (y : Ticket) (i : ℕ) (hi : i<44)
structure Factor (m : ℕ) where
 spare : Ticket → ℚ
 W : Fin m → Ticket → ℚ
include hi in
structure Mixture (m : ℕ) where
 count : ℕ
 component : Fin count → Factor m
include hi in
abbrev Decomposition (u : Joint.Query) (C : Programs (firstFrame k y i) k (i+1) u) (n : ℕ) :=
 ∀ a d s e,Fin 6 → Fin (C a d s e).count → Mixture (n-3)
variable (u : Joint.Query) (C : Programs (firstFrame k y i) k (i+1) u)
 (M : Decomposition k y i u C n)
include hi in
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
