import Uniform2752LargeFirstReadPairs
import Uniform2752LargeFirstReadLinks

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

theorem by_point (a : Visits t c P N) (i : I) (hi : i ∈ D) (j : I) (hj : j ∈ D)
    (agree : ∀ y, priority (b.loc y) < priority (b.loc a) → b.pick y j = b.pick y i)
    (dur : (b.loc a).start < (b.loc a).finish)
    (cont : (b.loc a).continued = true)
    (hit : ∃ z, (b.point z).start = (b.loc a).start ∧ ∀ l ∈ D, b.obs z l = b.pick a l) :
    b.pick a j = b.pick a i := by
  obtain ⟨z,time,all⟩ := hit
  rw [← all j hj,← all i hi]
  exact agree (.inl z) (preceding_priority (h.pt z).1.ge
    (Or.inr ⟨(h.pt z).1.trans time,cont,dur⟩))

theorem determined (a : Visits t c P N) (ha : (b.loc a).continued = true)
    (i : I) (hi : i ∈ D) (j : I) (hj : j ∈ D)
    (agree : ∀ y, priority (b.loc y) < priority (b.loc a) → b.pick y j = b.pick y i) :
    b.pick a j = b.pick a i := by
  rcases a with z|a|n
  · exact Bool.noConfusion ((h.pt z).2.1.symm.trans ha)
  · have dur := (p.run_times k t r c x a).2.1
    rcases a with e|a|a
    · apply p.entry_causal k t r S c (b.labels j) x (b.naming j) b.fallback (b.tape j)
        (h.active j hj) e (b.labels i) (b.naming i) (b.tape i) (h.active i hi)
      · intro a lt
        exact agree (.inr (.inl (.inr (.inl a)))) (earlier_priority lt)
      intro a lt
      exact agree (.inr (.inl (.inr (.inr a)))) (earlier_priority lt)
    · exact Bool.noConfusion (show false = true from ha)
    exact b.by_point D h _ i hi j hj agree dur ha (h.forced i hi a)
  exact b.by_point D h _ i hi j hj agree (Nat.lt_succ_self _) ha (h.declined i hi n)

theorem schedule [Subsingleton N] (o : Fin (Event.width k))
    (owner : o.val = ((Event.path k r).site 0).val) :
    ScheduleFacts o S b.loc b.pick D := by
  refine ⟨fun a => (b.span D h a).1,fun a => (b.span D h a).2,b.apart D h,
    b.positive D h,?_,b.determined D h,b.inside D h⟩
  intro i hi a ha
  rw [owner]
  exact b.link D h i hi a ha

#print axioms schedule
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
