import Uniform2752LargeFirstReadInside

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

theorem source_eq (i : I) (hi : i ∈ D) (a y : Visits t c P N) (hit : b.pick y i = b.pick a i)
    (time : (b.loc y).finish = (b.loc a).start) : (b.loc y).dst = (b.loc a).src := by
  have left := (b.witness D h i hi y).2.1
  rw [time,hit] at left
  exact left.symm.trans (b.witness D h i hi a).1

theorem point_link (i : I) (hi : i ∈ D) (a : Visits t c P N)
    (dur : (b.loc a).start < (b.loc a).finish)
    (marker : ∃ z, (b.point z).start = (b.loc a).start ∧ ∀ j ∈ D, b.obs z j = b.pick a j) :
    ∃ y, b.pick y i = b.pick a i ∧ (b.loc y).finish = (b.loc a).start ∧
      (b.loc y).dst = (b.loc a).src ∧ (b.loc a).start < (b.loc a).finish := by
  obtain ⟨z,time,all⟩ := marker
  have meet := (h.pt z).1.trans time
  exact ⟨.inl z,all i hi,meet,b.source_eq D h i hi _ _ (all i hi) meet,dur⟩

theorem link (i : I) (hi : i ∈ D) (a : Visits t c P N) (ha : (b.loc a).continued = true) :
    ((b.loc a).start = 0 ∧ (b.loc a).src = ((Event.path k r).site 0).val ∧ b.pick a i ∈ S ∧
      ∀ y, (b.loc y).finish ≠ 0 ∨ b.pick y i ≠ b.pick a i) ∨
    ∃ y, b.pick y i = b.pick a i ∧ (b.loc y).finish = (b.loc a).start ∧
      (b.loc y).dst = (b.loc a).src ∧ (b.loc a).start < (b.loc a).finish := by
  rcases a with z|a|n
  · exact (Bool.noConfusion ((h.pt z).2.1.symm.trans ha))
  · have dur := (p.run_times k t r c x a).2.1
    rcases a with e|a|a
    · rcases p.entry_link k t r S c (b.labels i) x (b.naming i) b.fallback (b.tape i)
        (h.active i hi) e with ⟨zero,src,mem⟩|⟨y,hit,meet,site⟩
      · exact Or.inl ⟨zero,src,mem,fun y => Or.inl (b.nonzero D h i hi y)⟩
      exact Or.inr ⟨.inr (.inl y),hit,meet,site,dur⟩
    · exact Bool.noConfusion (show false = true from ha)
    exact Or.inr (b.point_link D h i hi _ dur (h.forced i hi a))
  exact Or.inr (b.point_link D h i hi _ (Nat.lt_succ_self _) (h.declined i hi n))

#print axioms link
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
