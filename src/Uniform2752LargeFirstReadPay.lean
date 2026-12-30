import Uniform2752LargeFirstReadLayout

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

variable [Fintype P] [Fintype N] [DecidableEq P] [DecidableEq N] [Subsingleton N]
    {n : ℕ} (e : Fin n ≃ Visits t c P N) (m : ℕ)
    (M A : Finset P) (guard : P → Bool)

variable (layout : b.Layout D M A guard) (sorted : Monotone (fun z => priority (b.loc (e z))))

include layout h in
theorem stop_fresh (a : Visits t c P N) (no : (b.loc a).continued = false) :
    (b.loc a).start ≤ 44 := by
  rcases a with z|u|n
  · exact layout.stop z
  · exact (p.run_times k t r c x u).2.1.le.trans (p.run_stop k t r c x u)
  exact Bool.noConfusion (show true = false from no)

include layout sorted h in
theorem paid : b.Paid D e m (b.rateAt e m M guard) (b.donor A) := by
  constructor
  · intro a yes
    unfold rateAt
    rw [if_pos yes]
  · intro a no
    refine ⟨b.stop_fresh D h M A guard layout a no,?_⟩
    unfold rateAt
    rw [if_neg (by simp [no])]
    rcases a with z|u|n
    · exact ⟨guard z,layout.endAt z,layout.frame z,_,b.reserve_ok D e M A guard layout z,
        le_max_right _ _⟩
    · rcases u with u|u|u
      · exact Bool.noConfusion (show true = false from no)
      · rcases u with ⟨z,u⟩
        exact ⟨false,fun bad => Bool.noConfusion bad,extra_frame ⟨z,u⟩
          (p := p) (k := k) (t := t) (r := r) (x := x) (c := c),
          _,b.block_deduction D h e z u,le_max_right _ _⟩
      exact Bool.noConfusion (show true = false from no)
    exact Bool.noConfusion (show true = false from no)
  intro a no i hi z last
  exact b.allowed_point D h e sorted A layout.closed a (b.stop_fresh D h M A guard layout a no)
    no i hi z last

#print axioms paid
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
