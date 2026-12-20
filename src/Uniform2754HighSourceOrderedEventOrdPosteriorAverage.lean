import Uniform2754HighSourceOrderedEventOrdPosteriorGuard
import Uniform2754HighSourceOrderedEventOrdPosteriorCell

/-! The final bound averages the continuation after pricing each target separately. No uniform last-rank assumption is needed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

open OrbitLimits.Suffix.AnyCut

variable {q : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (k : Fin 3) (j : ℕ) (m : Fin 9)
    (B : Ticket → BlockData q X) (s : Ticket → X) (screen : Ticket → Bucket q → Prop)

def terminalPrice (t : Ticket) := guardPrice k t (B t) (s t) (screen t)

theorem guard_average (dates : ∀ t i, i < 11 → (B t).index i < 11)
    (hs : ∀ t v, physicalEvent k q j m t v → screen t v)
    (hc : cellError k B s (terminalPrice k B s screen) = 0) :
    Forest.Physical.piece k q j m ≤ Load.unitCap k *
      avg (fun t => ET (kernelT k t (B t)) (terminalPrice k B s screen t) 11 (s t)) := by
  refine piece_bound k q j m _ _ ?_ le_rfl
  intro t
  have valid : ∀ i < 11, ∀ v, physicalEvent k q j m t v → passes k t (B t) i v :=
    fun i hi v hv => physical_valid k q j m t v hv _ (dates t i hi) _
  exact through_history k t (B t) 11 (s t) _ _ valid
    ((cellError_iff k B s _).mp hc t)
    (terminal_guard k t (B t) (s t) (screen t) j m (hs t))

#print axioms guard_average
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
