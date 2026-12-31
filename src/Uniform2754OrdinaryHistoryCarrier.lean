import Uniform2754OrdinaryHistorySource
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
variable {X : Type} {k : Fin 3} {r : Ticket} {j : ℕ} {p : X → Path} {s : Fin 3}
def arrival (j : ℕ) (s i : Fin 3) := j+1+level (far s) (near s) i
structure Carrier (p : X → Path) (k : Fin 3) (r : Ticket) (j : ℕ) (s : Fin 3) where
 bit : Bool
 S : Fin 3 → Finset X
 M : Fin 3 → ℚ
 old : ∀ i,Sparse p blank (S i) (arrival j s i) (M i)
 loc : ∀ i,∀ l ∈ S i,(firstFrame k r j).atSite (level (far s) (near s) i)
  ((p l).site (arrival j s i)) (startSite (near s) bit.toNat i)
variable {A : Carrier p k r j s}
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
