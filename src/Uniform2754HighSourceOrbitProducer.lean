import Alias29ContactsMarkDistinct
import Uniform2754HighSourceOrbitSplit
import Uniform2754HighSourceOrbitOwners
import Uniform2754HighSourceRule
import Alias29ContactsPairAverage
import Uniform2754HighSourceHand
import Uniform2754HighSourceOwnerPath
import Uniform2754HighSourceOrbitFirst
import Alias29PinReuse
import Uniform2754HighSourceOrbitReceipts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 17000
variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)
structure Part (n : ℕ) where
 u : Joint.Query
 age : u.floorAge = floor k i
 p : ℕ → ℚ
 nn : ∀ a,0 ≤ p a
 C : Programs (firstFrame k y i) k (i+1) u
 init : ∀ a d s e,(C a d s e).P=tight s (firstFrame k y i) k (i+1)
 D : Bucket 3 → Bool → Demands u C n
 budget : ∀ x v,prefixBill k i y u p C (D x v) x
 grid : Joint.Grid
 nextStep : ∀ a d, a+d≤u.total → ∀ s e,e ∈ Joint.terms.toFinset → (s=.full ∨ u.floorAge=0) →
  futureSum (C a d s e) ≤ shifted grid u.grant a d e
include hn in
include hn in
variable {J : Type} [Fintype J] (cut : Shape → ℕ) (R : J → Part k i y n)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch Deck
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)
 (s : Shape) (cut : ℕ) (x : Bucket 3) (b : Bucket n) (v : Bool) (z : Ticket)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch Deck Paths
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)
 (s : Shape) (x : Bucket 3) (b : Bucket n) (v : Bool) (z : Ticket)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 16000
variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)
 (s : Shape) (x : Bucket 3) (b : Bucket n) (v : Bool) (z : Ticket)
variable (u : Joint.Query) (C : Programs (firstFrame k y i) k (i+1) u)
 (D : Ticket → Demands u C n)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 17500
variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)
 {J : Type} [Fintype J] (R : J → Part k i y n)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
