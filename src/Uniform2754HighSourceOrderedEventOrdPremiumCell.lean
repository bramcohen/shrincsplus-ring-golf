import Uniform2754HighSourceOrderedEventOrdPremiumHistory
import Uniform2754HighSourceOrderedEventOrdPremiumPiece

/-! A per-cell interface for the ordered load table. The initial price is
averaged over targets. The continuation and terminal obligations refer to
the actual accumulated histories of the bucket. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

open OrbitLimits.Suffix.AnyCut

structure TicketInput (k : Fin 3) (u q j : ℕ) (m : Fin 9) (x : Ticket)
    (X : Type) [Fintype X] [DecidableEq X] where
  data : BlockData q X
  start : X
  g : X → ℚ
  V : ℕ → X → ℚ
  dates : ∀ i < 11, data.index i < 11
  distinct : Set.InjOn data.index ↑(range 11)
  nonneg : ∀ i z, 0 ≤ V i z
  base : ∀ z, g z ≤ V 0 z
  rows : ∀ i < 11, ∀ z, RowInput k x data u j V i z
  continuation : ConditionalContinuation k x data 11 start g
  terminal : ∀ z E, Reach k x data 11 start 0 z E →
    probability (fun v => E v ∧ physicalEvent k q j m x v) ≤ probability E * g z

variable {k : Fin 3} {u q j : ℕ} {m : Fin 9} {X : Type} [Fintype X] [DecidableEq X]

def ticketPrice {x : Ticket} (c : TicketInput k u q j m x X) : ℚ :=
  cellScale u j c.data.days * c.V 11 c.start

theorem ticket_bound {x : Ticket} (c : TicketInput k u q j m x X) :
    probability (physicalEvent k q j m x) ≤ ticketPrice c := by
  have valid : ∀ i < 11, ∀ v, physicalEvent k q j m x v → passes k x c.data i v :=
    fun i hi v hv => physical_valid k q j m x v hv _ (c.dates i hi) _
  exact (through_history k x c.data 11 c.start c.g _ valid c.continuation c.terminal).trans
    (kernel_bound k x c.data u j 11 c.V c.g c.distinct c.nonneg c.base c.rows c.start)

theorem physical_cell (price : ℚ) (c : ∀ x, TicketInput k u q j m x X)
    (hp : avg (fun x => ticketPrice (c x)) ≤ price) :
    Forest.Physical.piece k q j m ≤ Load.unitCap k * price :=
  piece_bound k q j m _ price (fun x => ticket_bound (c x)) hp

#print axioms physical_cell
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
