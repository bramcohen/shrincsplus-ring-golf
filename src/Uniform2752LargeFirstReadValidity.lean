import Uniform2752LargeFirstReadBand
import Uniform2752LargeFirstReadStart
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)

variable (guard : P → Bool)

theorem far_of_frame (z : P) (dest : target (Event.path k r) (b.point z) (guard z)) :
    Donor.distant (Event.path k r) (b.point z).start (b.point z).src := by
  unfold target at dest
  split at dest
  · exact dest
  obtain ⟨s,g,hg,time,span⟩ := dest
  rw [← time]
  exact placed_distant _ _ _ _ hg span

theorem later_of_active (i : I)
    (ok : p.Active k t r S c (b.labels i) x (b.naming i) (b.tape i)) (a : Extras t c) :
    0 < (p.extraPoint k t r c x a).start := by
  let l := extraLabel t c (b.naming i) a
  apply far_time k r (b.tape i) l
  have atStart : ((paths45 k (b.tape i) l).site (p.extraPoint k t r c x a).start).val =
      Rank.arrivalSite (Event.path k r) (p.extraPoint k t r c x a).start :=
    (p.run_witness k t r S c (b.labels i) x (b.naming i) b.fallback (b.tape i)
      ok (.inr (.inl a))).1
  rw [atStart]
  exact extra_far k r _

theorem different_of_miss (i : I)
    (ok : p.Active k t r S c (b.labels i) x (b.naming i) (b.tape i)) (z : P)
    (miss : ((paths45 k (b.tape i) (b.obs z i)).site (b.point z).start).val ≠
      Rank.arrivalSite (Event.path k r) (b.point z).start)
    (a : Extras t c) (eq : (b.point z).start = (p.extraPoint k t r c x a).start) :
    b.obs z i ≠ extraLabel t c (b.naming i) a := by
  intro same
  apply miss
  rw [eq,same]
  exact (p.run_witness k t r S c (b.labels i) x (b.naming i) b.fallback (b.tape i)
    ok (.inr (.inl a))).1

theorem different_of_bit (i : I)
    (ok : p.Active k t r S c (b.labels i) x (b.naming i) (b.tape i)) (z : P)
    (miss : (paths45 k (b.tape i) (b.obs z i)).dir (b.point z).start =
      (Event.path k r).dir (b.point z).start)
    (a : Extras t c) (eq : (b.point z).start = (p.extraPoint k t r c x a).start) :
    b.obs z i ≠ extraLabel t c (b.naming i) a := by
  intro same
  rw [eq,same] at miss
  have read := p.run_witness k t r S c (b.labels i) x (b.naming i) b.fallback (b.tape i)
    ok (.inr (.inl a))
  have bit := read.2.2 _ le_rfl (p.run_times k t r c x (.inr (.inl a))).2.1
  have bad := miss.symm.trans bit
  simp only [runDirection,runPoint,Sum.elim_inr,Sum.elim_inl,extraDir,extraPoint,
    Rank.incomingDir,Rank.incomingInterval,if_true] at bad
  exact (Bool.eq_not_self _).mp bad

end Reads
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)

variable (guard : P → Bool)

theorem different_of_fixed (i : I)
    (ok : p.Active k t r S c (b.labels i) x (b.naming i) (b.tape i)) (z : P)
    (d : Fixed c) (date : (b.point z).start = (p.fixedPoint k t r c x d).start)
    (label : b.obs z i = fixedLabel c (b.labels i) b.fallback d)
    (a : Extras t c) (eq : (b.point z).start = (p.extraPoint k t r c x a).start) :
    b.obs z i ≠ extraLabel t c (b.naming i) a := by
  obtain ⟨u,j⟩ := d
  obtain ⟨w,l⟩ := a
  have same := date.symm.trans eq
  change 4*u.val + ((compulsory c u).getD 0).val =
    4*w.val + ((x w).2.2.1 l).1.val.val at same
  have uw : u = w := by omega
  subst w
  rw [label]
  exact (p.extra_not_fixed k t r S c (b.labels i) x (b.naming i) b.fallback (b.tape i)
    ok u l j).symm

def Safe (i : I) (z : P) : Prop :=
  ((paths45 k (b.tape i) (b.obs z i)).site (b.point z).start).val =
    Rank.arrivalSite (Event.path k r) (b.point z).start →
  (paths45 k (b.tape i) (b.obs z i)).dir (b.point z).start =
    (Event.path k r).dir (b.point z).start ∨
  ∃ d, (b.point z).start = (p.fixedPoint k t r c x d).start ∧
    b.obs z i = fixedLabel c (b.labels i) b.fallback d

theorem different_of_safe (i : I)
    (ok : p.Active k t r S c (b.labels i) x (b.naming i) (b.tape i)) (z : P)
    (safe : b.Safe i z)
    (a : Extras t c) (eq : (b.point z).start = (p.extraPoint k t r c x a).start) :
    b.obs z i ≠ extraLabel t c (b.naming i) a := by
  by_cases hit : ((paths45 k (b.tape i) (b.obs z i)).site (b.point z).start).val =
      Rank.arrivalSite (Event.path k r) (b.point z).start
  · rcases safe hit with bit | ⟨d,hd,hl⟩
    · exact b.different_of_bit i ok z bit a eq
    exact b.different_of_fixed i ok z d hd hl a eq
  exact b.different_of_miss i ok z hit a eq

end Reads
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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

end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
