import Uniform2752LargeFirstReadCollision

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

variable (guard : P → Bool)

theorem valid_of_schedule
    (frame : ∀ z, target (Event.path k r) (b.point z) (guard z))
    (pt : ∀ z, (b.point z).finish = (b.point z).start ∧ (b.point z).continued = false ∧
      (b.point z).finish ≤ 45)
    (stop : ∀ n, b.date n < 45)
    (active : ∀ i ∈ D, p.Active k t r S c (b.labels i) x (b.naming i) (b.tape i))
    (observe : ∀ i ∈ D, ∀ z, (b.point z).witness (paths45 k (b.tape i) (b.obs z i)) (fun _ => false))
    (decline : ∀ i ∈ D, ∀ n, (Rank.decline (Event.path k r) (b.date n)).witness
      (paths45 k (b.tape i) (b.near n i)) (Event.path k r).dir)
    (separate : ∀ i ∈ D, ∀ z w, (b.point z).start = (b.point w).start → b.obs z i = b.obs w i → z = w)
    (forced : ∀ i ∈ D, ∀ a, ∃ z, (b.point z).start = (p.fixedPoint k t r c x a).start ∧
      ∀ j ∈ D, b.obs z j = fixedLabel c (b.labels j) b.fallback a)
    (declined : ∀ i ∈ D, ∀ n, ∃ z, (b.point z).start = b.date n ∧ ∀ j ∈ D, b.obs z j = b.near n j)
    (safe : ∀ i ∈ D, ∀ z, (b.point z).start < 44 → b.Safe i z) : b.Valid D := by
  have far : ∀ i ∈ D, ∀ z, Donor.distant (Event.path k r) (b.point z).start
      ((paths45 k (b.tape i) (b.obs z i)).site (b.point z).start).val := by
    intro i hi z
    rw [(observe i hi z).1]
    exact b.far_of_frame guard z (frame z)
  have early (z : P) (a : Extras t c)
      (eq : (b.point z).start = (p.extraPoint k t r c x a).start) : (b.point z).start < 44 := by
    rw [eq]
    exact (p.run_times k t r c x (.inr (.inl a))).2.1.trans_le
      (p.run_stop k t r c x (.inr (.inl a)))
  exact ⟨pt,stop,active,observe,decline,separate,
    fun i hi z => distant_ne _ _ _ (far i hi z),
    fun i hi z a eq => b.different_of_safe i (active i hi) z (safe i hi z (early z a eq)) a eq,
    fun i hi z => far_time k r (b.tape i) _ _ (far i hi z),
    fun i hi => b.later_of_active i (active i hi),forced,declined⟩

#print axioms valid_of_schedule
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
