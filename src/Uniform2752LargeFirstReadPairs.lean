import Uniform2752LargeFirstReadVisitFacts

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)
include h

theorem point_decline (i : I) (hi : i ∈ D) (z : P) (n : N) (eq : b.obs z i = b.near n i) :
    preceding (b.loc (.inl z)) (b.loc (.inr (.inr n))) ∨
    preceding (b.loc (.inr (.inr n))) (b.loc (.inl z)) := by
  have far := h.far i hi z
  rw [eq] at far
  exact decline_point (h.decline i hi n) _ (h.pt z).1 far

theorem run_decline (i : I) (hi : i ∈ D) (a : Runs t c) (n : N) (eq : b.name a i = b.near n i) :
    preceding (b.loc (.inr (.inr n))) (b.loc (.inr (.inl a))) ∨
    preceding (b.loc (.inr (.inl a))) (b.loc (.inr (.inr n))) := by
  have hit := h.decline i hi n
  rw [← eq] at hit
  exact p.decline_run k t r S c (b.labels i) x (b.naming i) b.fallback (b.tape i)
    (h.active i hi) a _ hit

theorem apart [Subsingleton N] (i : I) (hi : i ∈ D) (a d : Visits t c P N)
    (ne : a ≠ d) (eq : b.pick a i = b.pick d i) :
    preceding (b.loc a) (b.loc d) ∨ preceding (b.loc d) (b.loc a) := by
  rcases a with z|a|n <;> rcases d with w|d|m
  · exact b.points D h i hi z w (fun e => ne (by rw [e])) eq
  · exact b.mixed D h i hi z d eq
  · exact b.point_decline D h i hi z m eq
  · exact (b.mixed D h i hi w a eq.symm).symm
  · exact p.run_apart k t r S c (b.labels i) x (b.naming i) b.fallback (b.tape i)
      (h.active i hi) a d (fun e => ne (by rw [e])) eq
  · exact (b.run_decline D h i hi a m eq).symm
  · exact (b.point_decline D h i hi w n eq.symm).symm
  · exact b.run_decline D h i hi d n eq.symm
  exact (ne (by rw [Subsingleton.elim n m])).elim

#print axioms apart
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
