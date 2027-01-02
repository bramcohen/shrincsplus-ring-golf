import Uniform2752LargeFirstReadTransfer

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

#print axioms different_of_safe
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
