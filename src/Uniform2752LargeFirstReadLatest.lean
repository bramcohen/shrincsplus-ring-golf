import Uniform2752LargeFirstReadNext
import Uniform2752LargeFirstReadExitCost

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

variable [Subsingleton N] {n : ℕ} (e : Fin n ≃ Visits t c P N)
    (sorted : Monotone (fun z => priority (b.loc (e z))))
    (i : I) (hi : i ∈ D)

/-- A final ordinary tip may be read at 45, but never from a
label at the center at 44. -/
def centerStop (a : Visits t c P N) : Prop :=
  ∀ i ∈ D, (paths45 k (b.tape i) (b.pick a i)).site 44 = (Event.path k r).site 44 →
    (b.loc a).start ≤ 44

include sorted hi

theorem prior_gap (u a : Visits t c P N) (lt : e.symm u < e.symm a)
    (eq : b.pick u i = b.pick a i) (fresh : (b.loc a).continued = false) :
    (b.loc u).finish < (b.loc a).start := by
  have le := sorted lt.le
  simp only [e.apply_symm_apply] at le
  have ne : u ≠ a := fun h => lt.ne (congrArg e.symm h)
  rcases b.apart D h i hi u a ne eq with left|right
  · exact left.resolve_right (fun hz => Bool.noConfusion (fresh.symm.trans hz.2.1))
  exact ((preceding_priority (b.span D h a).1 right).not_ge le).elim

theorem replaced (u v a : Visits t c P N)
    (time : (b.loc u).finish = (b.loc v).start)
    (meet : b.pick u i = b.pick v i)
    (yes : (b.loc v).continued = true) (dur : (b.loc v).start < (b.loc v).finish)
    (last : latest b.pick e i u a) (fresh : (b.loc a).continued = false) : False := by
  have lt := b.prior_gap D h e sorted i hi u a last.1 last.2.1 fresh
  have earlier (x y : Visits t c P N) (less : priority (b.loc x) < priority (b.loc y)) :
      e.symm x < e.symm y := by
    by_contra! rev
    have le := sorted rev
    simp only [e.apply_symm_apply] at le
    exact less.not_ge le
  exact last.2.2 v
    (earlier u v (preceding_priority (b.span D h u).1 (Or.inr ⟨time,yes,dur⟩)))
    (earlier v a (earlier_priority (time.symm.trans_lt lt))) (meet.symm.trans last.2.1)

theorem latest_exit (u : Runs t c) (a : Visits t c P N)
    (last : latest b.pick e i (.inr (.inl u)) a)
    (fresh : (b.loc a).continued = false) (stop : b.centerStop D a) :
    b.out (.inr (.inl u)) := by
  by_contra stay
  have lt := b.prior_gap D h e sorted i hi _ _ last.1 last.2.1 fresh
  have early : (p.runPoint k t r c x u).finish < 44 := by
    by_contra! late
    have time := le_antisymm (p.run_stop k t r c x u) late
    have hit := (p.run_witness k t r S c (b.labels i) x (b.naming i) b.fallback
      (b.tape i) (h.active i hi) u).2.1.trans (not_ne_iff.mp stay)
    rw [time] at hit
    apply (lt.trans_le (stop i hi ?_)).not_ge late
    rw [← last.2.1]
    exact Fin.ext hit
  obtain ⟨j,eq,time⟩ := p.next_entry k t r S c (b.labels i) x (b.naming i) b.fallback
    (b.tape i) (h.active i hi) u stay early
  exact b.replaced D h e sorted i hi (.inr (.inl u)) (.inr (.inl (.inl j))) a time.symm eq.symm rfl
    (p.run_times k t r c x (.inl j)).2.1 last fresh

#print axioms latest_exit
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
