import Uniform2752LargeFirstReadSource
import Uniform2752LargeFirstReadDecline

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
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
