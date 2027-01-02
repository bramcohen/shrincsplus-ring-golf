import Uniform2752LargeFirstReadSource
import Uniform2752LargeFirstReadDecline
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

/-- The same requests for every record, with only the labels varying.
P indexes observations and N indexes the optional declined arrival. -/
structure Reads (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (x : p.History k t c) (I P N : Type) where
  fallback : Fin q
  tape : I → Fin q → Donor.Tape45 (Event.width k)
  labels : I → Fin 11 → Option (Fin q)
  naming : I → (z : Fin 11) → Naming q t c z
  point : P → Interval
  obs : P → I → Fin q
  date : N → ℕ
  near : N → I → Fin q

abbrev Visits (t : Timeline) (c : Change) (P N : Type) := P ⊕ Runs t c ⊕ N

namespace Reads

variable (b : p.Reads k t r S c x I P N)

def loc : Visits t c P N → Interval :=
  Sum.elim b.point (Sum.elim (p.runPoint k t r c x) (fun n => Rank.decline (Event.path k r) (b.date n)))

def name (a : Runs t c) (i : I) :=
  p.runLabel k t r S c (b.labels i) x (b.naming i) b.fallback a

def pick : Visits t c P N → I → Fin q :=
  Sum.elim b.obs (Sum.elim b.name b.near)

def direction (_b : p.Reads k t r S c x I P N) : Visits t c P N → ℕ → Bool :=
  Sum.elim (fun _ _ => false) (Sum.elim (p.runDirection k t r c x) (fun _ => (Event.path k r).dir))

variable (D : Finset I)

structure Valid : Prop where
  pt : ∀ z, (b.point z).finish = (b.point z).start ∧ (b.point z).continued = false ∧
    (b.point z).finish ≤ 45
  stop : ∀ n, b.date n < 45
  active : ∀ i ∈ D, p.Active k t r S c (b.labels i) x (b.naming i) (b.tape i)
  observe : ∀ i ∈ D, ∀ z, (b.point z).witness (paths45 k (b.tape i) (b.obs z i)) (fun _ => false)
  decline : ∀ i ∈ D, ∀ n, (Rank.decline (Event.path k r) (b.date n)).witness
    (paths45 k (b.tape i) (b.near n i)) (Event.path k r).dir
  separate : ∀ i ∈ D, ∀ z w, (b.point z).start = (b.point w).start → b.obs z i = b.obs w i → z = w
  far : ∀ i ∈ D, ∀ z, ¬ Rank.adjacent (Event.path k r) (b.point z).start
    ((paths45 k (b.tape i) (b.obs z i)).site (b.point z).start).val
  fresh : ∀ i ∈ D, ∀ z (a : Extras t c), (b.point z).start = (p.extraPoint k t r c x a).start →
    b.obs z i ≠ extraLabel t c (b.naming i) a
  positive : ∀ i ∈ D, ∀ z, 0 < (b.point z).start
  later : ∀ i ∈ D, ∀ a, 0 < (p.extraPoint k t r c x a).start
  forced : ∀ i ∈ D, ∀ a, ∃ z, (b.point z).start = (p.fixedPoint k t r c x a).start ∧
    ∀ j ∈ D, b.obs z j = fixedLabel c (b.labels j) b.fallback a
  declined : ∀ i ∈ D, ∀ n, ∃ z, (b.point z).start = b.date n ∧ ∀ j ∈ D, b.obs z j = b.near n j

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
include h

theorem span (a : Visits t c P N) :
    (b.loc a).start ≤ (b.loc a).finish ∧ (b.loc a).finish ≤ 45 := by
  rcases a with z|a|n
  · exact ⟨(h.pt z).1.ge,(h.pt z).2.2⟩
  · exact ⟨(p.run_times k t r c x a).2.1.le,(p.run_stop k t r c x a).trans (by decide)⟩
  exact ⟨Nat.le_succ _,h.stop n⟩

theorem witness (i : I) (hi : i ∈ D) (a : Visits t c P N) :
    (b.loc a).witness (paths45 k (b.tape i) (b.pick a i)) (b.direction a) := by
  rcases a with z|a|n
  · exact h.observe i hi z
  · exact p.run_witness k t r S c (b.labels i) x (b.naming i) b.fallback
      (b.tape i) (h.active i hi) a
  exact h.decline i hi n

theorem points (i : I) (hi : i ∈ D) (z w : P) (ne : z ≠ w) (eq : b.obs z i = b.obs w i) :
    preceding (b.point z) (b.point w) ∨ preceding (b.point w) (b.point z) := by
  rcases lt_or_gt_of_ne (fun e => ne (h.separate i hi z w e eq)) with lt|gt
  · exact Or.inl (Or.inl ((h.pt z).1.trans_lt lt))
  exact Or.inr (Or.inl ((h.pt w).1.trans_lt gt))

theorem mixed (i : I) (hi : i ∈ D) (z : P) (a : Runs t c) (eq : b.obs z i = b.name a i) :
    preceding (b.point z) (p.runPoint k t r c x a) ∨ preceding (p.runPoint k t r c x a) (b.point z) := by
  have far := h.far i hi z
  rw [eq] at far
  apply p.point_run_apart k t r S c (b.labels i) x (b.naming i) b.fallback
    (b.tape i) (h.active i hi) _ (h.pt z).1 a far
  intro meet
  rcases a with a|a|a
  · rfl
  · exact (h.fresh i hi z a meet eq).elim
  rfl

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
include h

theorem point_decline (i : I) (hi : i ∈ D) (z : P) (n : N) (eq : b.obs z i = b.near n i) :
    preceding (b.loc (.inl z)) (b.loc (.inr (.inr n))) ∨
    preceding (b.loc (.inr (.inr n))) (b.loc (.inl z)) := by
  have far := h.far i hi z
  rw [eq] at far
  exact decline_point (h.decline i hi n) _ (h.pt z).1 far

theorem run_decline (i : I) (hi : i ∈ D) (a : Runs t c) (n : N) (eq : b.name a i = b.near n i) :
    preceding (b.loc (.inr (.inr n))) (b.loc (.inr (.inl a))) ∨
    preceding (b.loc (.inr (.inl a))) (b.loc (.inr (.inr n))) := by
  have hit := h.decline i hi n
  rw [← eq] at hit
  exact p.decline_run k t r S c (b.labels i) x (b.naming i) b.fallback (b.tape i)
    (h.active i hi) a _ hit

theorem apart [Subsingleton N] (i : I) (hi : i ∈ D) (a d : Visits t c P N)
    (ne : a ≠ d) (eq : b.pick a i = b.pick d i) :
    preceding (b.loc a) (b.loc d) ∨ preceding (b.loc d) (b.loc a) := by
  rcases a with z|a|n <;> rcases d with w|d|m
  · exact b.points D h i hi z w (fun e => ne (by rw [e])) eq
  · exact b.mixed D h i hi z d eq
  · exact b.point_decline D h i hi z m eq
  · exact (b.mixed D h i hi w a eq.symm).symm
  · exact p.run_apart k t r S c (b.labels i) x (b.naming i) b.fallback (b.tape i)
      (h.active i hi) a d (fun e => ne (by rw [e])) eq
  · exact (b.run_decline D h i hi a m eq).symm
  · exact (b.point_decline D h i hi w n eq.symm).symm
  · exact b.run_decline D h i hi d n eq.symm
  exact (ne (by rw [Subsingleton.elim n m])).elim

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

end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
