import Uniform2752LargeFirstReadDonor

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

variable [DecidableEq P] [DecidableEq N] [Subsingleton N] {n : ℕ}
  (e : Fin n ≃ Visits t c P N) (sorted : Monotone (fun z => priority (b.loc (e z))))
  (A : Finset P) (off : ∀ z ∉ A, ∀ i ∈ D, b.closed z i)

include sorted off in
theorem allowed_point (a : Visits t c P N)
    (fresh : (b.loc a).continued = false) (i : I) (hi : i ∈ D)
    (z : P) (last : latest b.pick e i (.inl z) a) :
    (leg (b.point z) (b.loc a)).delta / 2^((b.loc a).finish-(b.loc a).start) ≤
      b.donor A (.inl z) a := by
  have mem : z ∈ A := by
    by_contra miss
    rcases off z miss i hi with terminal|⟨v,time,same,yes,dur⟩
    · have gap := b.prior_gap D h e sorted i hi (.inl z) a last.1 last.2.1 fresh
      exact gap.not_ge (terminal a fresh last.2.1)
    exact b.replaced D h e sorted i hi (.inl z) v a time same yes dur last fresh
  rw [donor,if_pos (mem_image_of_mem _ mem),arc,if_neg (by simp [fresh])]
  exact le_rfl

omit h in
theorem closed_fixed (z : P) (i : I) (a : Fixed c)
    (same : b.obs z i = fixedLabel c (b.labels i) b.fallback a)
    (time : (b.point z).finish = (p.fixedPoint k t r c x a).start) : b.closed z i :=
  Or.inr ⟨.inr (.inl (.inr (.inr a))),time,same,rfl,(p.run_times k t r c x (.inr (.inr a))).2.1⟩

omit h in
theorem closed_decline (z : P) (i : I) (a : N)
    (same : b.obs z i = b.near a i)
    (time : (b.point z).finish = b.date a) : b.closed z i :=
  Or.inr ⟨.inr (.inr a),time,same,rfl,Nat.lt_succ_self _⟩

omit h in
theorem closed_guard (z : P) (i : I) (date : (b.point z).finish = 44)
    (stop : ∀ y, b.obs z i = b.obs y i → (b.point y).start ≤ 44) :
    b.closed z i := by
  left
  intro a fresh same
  rw [date]
  rcases a with y | u | n
  · exact stop y same
  · exact (p.run_times k t r c x u).2.1.le.trans (p.run_stop k t r c x u)
  exact Bool.noConfusion (show true = false from fresh)

#print axioms closed_guard
#print axioms allowed_point
#print axioms closed_fixed
#print axioms closed_decline
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
