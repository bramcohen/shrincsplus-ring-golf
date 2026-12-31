import Uniform2754OrdinaryHistoryDeepProbe
import Uniform2754OrdinaryHistoryBucket
import Uniform2754OrdinaryHistoryOmitWhole
import Uniform2754OrdinaryComputed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
abbrev Claims := Probe → Prop
variable {M : Type} [Fintype M] (f : Ticket → M)
variable (k : Fin 3) (j : ℕ) (r : Ticket)
structure Ledger (k : Fin 3) (j : ℕ) (r : Ticket) (S : Type) where
 tag : Claims → S → Prop
 empty : S
 seed : tag (fun _ => False) empty
 quote : ℕ → S → ℚ
 stop : ∀ x s,tag x s → Masks.ind (enough j x) ≤ quote 0 s
 add : ∀ n x s,tag x s →
  ∃ next : Ticket → S,
    (∀ a,tag (combineProbe x (probe k j r a)) (next a)) ∧
    avg (fun a => quote n (next a)) ≤ quote (n+1) s
variable {S : Type} (L : Ledger k j r S)
variable {S : Type}
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
