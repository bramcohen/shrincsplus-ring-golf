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

theorem positive (i : I) (hi : i ∈ D) (a : Visits t c P N) (ha : (b.loc a).continued = false) :
    0 < (b.loc a).start := by
  rcases a with z|a|n
  · exact h.positive i hi z
  · rcases a with a|a|a
    · exact Bool.noConfusion (show true = false from ha)
    · exact h.later i hi a
    exact Bool.noConfusion (show true = false from ha)
  exact Bool.noConfusion (show true = false from ha)

theorem nonzero (i : I) (hi : i ∈ D) (a : Visits t c P N) : (b.loc a).finish ≠ 0 := by
  rcases a with z|a|n
  · exact ((h.pt z).1.trans_ne (h.positive i hi z).ne')
  · exact (Nat.zero_lt_of_lt (p.run_times k t r c x a).2.1).ne'
  exact Nat.succ_ne_zero _

theorem inside (a : Visits t c P N) (ha : (b.loc a).continued = false) (i : I) (hi : i ∈ D)
    (mem : b.pick a i ∈ S) :
    ∃ y, priority (b.loc y) < priority (b.loc a) ∧ b.pick y i = b.pick a i := by
  obtain ⟨e,zero,eq⟩ := p.entry_source k t r S c (b.labels i) x (b.naming i) b.fallback
    (b.tape i) (h.active i hi) _ mem
  exact ⟨.inr (.inl (.inl e)),earlier_priority (zero.trans_lt (b.positive D h i hi a ha)),eq⟩

#print axioms inside
#print axioms nonzero
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
