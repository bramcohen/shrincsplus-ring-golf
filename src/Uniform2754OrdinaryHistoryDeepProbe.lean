import Uniform2754OrdinaryHistoryPositive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
def enough (j : ℕ) (m : Probe → Prop) :=
 j<44 ∧ ¬(∀ b,m (.early j b)) ∧
 (∀ i < j,∀ b,m (.early i b)) ∧
 (∀ i,j ≤ i → i<44 → ∀ ys : List Bool,ys.length=45-i → m (.later i ys)) ∧
 ∀ i,m (.last i)
variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket) (a : Bucket n)
variable {M : Type} [Fintype M] (f : Ticket → M) (g : M → Probe → Prop)
variable {M : Type} [Fintype M] (f : Ticket → M) (g : M → Probe → Prop)
 (P : (Probe → Prop) → Prop)
def combineProbe (x y : Probe → Prop) := fun q => x q ∨ y q
omit [Fintype M] in
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
