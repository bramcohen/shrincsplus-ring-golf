import Uniform2752LargeFirstReadVisits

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

theorem span (a : Visits t c P N) :
    (b.loc a).start ≤ (b.loc a).finish ∧ (b.loc a).finish ≤ 45 := by
  rcases a with z|a|n
  · exact ⟨(h.pt z).1.ge,(h.pt z).2.2⟩
  · exact ⟨(p.run_times k t r c x a).2.1.le,(p.run_stop k t r c x a).trans (by decide)⟩
  exact ⟨Nat.le_succ _,h.stop n⟩

theorem witness (i : I) (hi : i ∈ D) (a : Visits t c P N) :
    (b.loc a).witness (paths45 k (b.tape i) (b.pick a i)) (b.direction a) := by
  rcases a with z|a|n
  · exact h.observe i hi z
  · exact p.run_witness k t r S c (b.labels i) x (b.naming i) b.fallback
      (b.tape i) (h.active i hi) a
  exact h.decline i hi n

theorem points (i : I) (hi : i ∈ D) (z w : P) (ne : z ≠ w) (eq : b.obs z i = b.obs w i) :
    preceding (b.point z) (b.point w) ∨ preceding (b.point w) (b.point z) := by
  rcases lt_or_gt_of_ne (fun e => ne (h.separate i hi z w e eq)) with lt|gt
  · exact Or.inl (Or.inl ((h.pt z).1.trans_lt lt))
  exact Or.inr (Or.inl ((h.pt w).1.trans_lt gt))

theorem mixed (i : I) (hi : i ∈ D) (z : P) (a : Runs t c) (eq : b.obs z i = b.name a i) :
    preceding (b.point z) (p.runPoint k t r c x a) ∨ preceding (p.runPoint k t r c x a) (b.point z) := by
  have far := h.far i hi z
  rw [eq] at far
  apply p.point_run_apart k t r S c (b.labels i) x (b.naming i) b.fallback
    (b.tape i) (h.active i hi) _ (h.pt z).1 a far
  intro meet
  rcases a with a|a|a
  · rfl
  · exact (h.fresh i hi z a meet eq).elim
  rfl

#print axioms mixed
#print axioms witness
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
