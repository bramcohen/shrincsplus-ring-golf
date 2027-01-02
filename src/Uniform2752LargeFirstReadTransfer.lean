import Uniform2752LargeFirstReadBand
import Uniform2752LargeFirstReadStart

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

#print axioms later_of_active
#print axioms different_of_miss
#print axioms different_of_bit
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
