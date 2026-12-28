import Uniform2754ChainThreeNamedB
import Uniform2754ChainThreeNamedFar
import Uniform2754ChainRepairPhysicalBackward

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Three-grid brief **WordSupply**, admission part
(`docs/reduction/ThreeGridLeanPlan.md`: "On the first aligned transition with ℓ named B labels
prove m−e ≥ ℓ"). It joins `Uniform2754ChainThreeNamedB` (the count `ℓ ≤ m−e` under `honest`,
`far` and `inB`) to the carrier legs and to `Uniform2754ChainThreeNamedFar` (`far` for the three
named roles), as in `docs/reduction/ThreeGridSecond.md`, "A second-word exclusion", last
paragraph.

* `legsHonest`: every leg that `blocksOf` builds at date `d` from a feasible calendar has honest
  next lanes at `d+4`. It is `restore` (`Uniform2754ChainRepairPhysicalBackward`) applied to each
  suffix of the calendar.
* `opsEq`, `sourceEq`: the strip block `body u` has the leg's own operations, and before 32 the
  leg's source lane is `shift` of them with `last = false`.
* `legAdmit`: on a leg with honest next lanes, labels in lane `B` at `d` (`d ≠ 32`) on paths not
  `near` at `d+4` number at least `ℓ`, so `ℓ ≤ m−e` for `(body u).stat`.
* `Holds.namedAdmit` (Three side): the named roles `g 0, g 1, g 2` of a `Holds` term, with paths
  `Event.path k (b (g i).succ)` and target `Event.path k r`, at the first aligned transition
  `d = j+1`. Here `ℓ` is at most the number of named roles in lane `B` at `d`.
* `Holds.chainAdmit`: the same for every leg of `blocksOf` on a feasible calendar, with no lane
  hypothesis left.

The carrier labels are read as `a i := Event.path k (b i.succ)`, `w := Event.path k r`, the
per-lane form of `Uniform2754HighLoadCarrierFits` §2. That the encode round's `play`/`goal`
paths are these is the identification left open there; the carrier premises (`possible`,
`physical`, `fin`) are taken for these paths. Hypotheses are jointly satisfiable: `ℓ = 0`
meets `hl` for any leg, and `restore`'s premises are those of the carrier route.

Open input: the encode identification `play`/`goal` = `Event.path`
(`Uniform2754HighLoadCarrierFits` §2) is not proved here or on main.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section

namespace Coins.Account.NamedLink
open PhysicalRanks Paired Wide.Repair.Hybrid

variable {n s q v r : ℕ} {a : Fin n → Contacts.Path} {w : Contacts.Path} {bs : List ℕ}
    {us : Atlas (Fin n)} {R : Ranks (Fin n)} {p : Choose (Fin n)} {z : Lanes n} {X : Tracks n}

/-- Every leg built from a feasible calendar has honest next lanes four dates on. -/
theorem legsHonest (dates : calendar s bs)
    (e : Wide.Repair.Hybrid.possible p r q v a w R bs us)
    (physical : ∀ i b,Models (a i) w b (X i b))
    (fin : ∀ i,(z i).honest (a i) w 36) :
    ∀ d u, (d,u) ∈ bs.zip (blocksOf r (Wide.Repair.missing a w R) X z bs us) →
      ∀ i, (u.next i).honest (a i) w (d+4) := by
  induction bs generalizing us s with
  | nil => intro d u h; simp at h
  | cons b bs ih =>
    cases us with
    | nil => simp [Wide.Repair.Hybrid.possible] at e
    | cons y ys =>
      obtain ⟨rfl,_,tail⟩ := dates
      rw [Wide.Repair.Hybrid.possible] at e
      intro d u h
      simp only [blocksOf,List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩ | h
      · exact (restore tail e.2 physical fin).2
      · exact ih tail e.2 d u h

theorem opsEq (u : Leg n) (g d : ℕ) : (Colors.body u).ops g d = u.kinds g d := rfl

theorem sourceEq (u : Leg n) {g d : ℕ} (hd : d ≠ 32) :
    u.source g d = shift ((Colors.body u).ops g d) u.next false := by
  funext i
  simp [Leg.source,earlier,shift,opsEq,hd]

/-- The admission count on one leg. -/
theorem legAdmit (u : Leg n) {g d l : ℕ} (M : Finset (Fin n)) (hd : d ≠ 32)
    (honest : ∀ i, (u.next i).honest (a i) w (d+4)) (N : Finset (Fin n))
    (far : ∀ i ∈ N, ¬ near (a i) w (d+4)) (inB : ∀ i ∈ N, u.source g d i = .b)
    (hl : l ≤ N.card) :
    l ≤ ((Colors.body u).stat g d M).marks - ((Colors.body u).stat g d M).early :=
  NamedB.filterSound (Colors.body u) M u.next a w N hl (fun i _ => honest i) far
    (fun i hi => by rw [← sourceEq u hd]; exact inB i hi)

end Coins.Account.NamedLink
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
open _root_.Alias29.Digest (Ticket)
namespace Grant
namespace Project
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Reentry.Partial.Flex.Wide.Repair.Hybrid

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}
variable {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n} {r : Ticket} {b : Bucket (n+1)} {p : Atom n}

/-- The named roles in lane `B` at `d`. -/
def namedB (g : Fin 3 ↪ Fin n) (u : Coins.Account.Leg n) (route d : ℕ) : Finset (Fin 3) :=
  univ.filter fun i => u.source route d (g i) = .b

/-- On the first aligned transition `d = j+1`, `ℓ` named roles in lane `B` give `ℓ ≤ m−e`. -/
theorem Holds.namedAdmit (h : Holds j s hj g k r b p) (u : Coins.Account.Leg n)
    {route d l : ℕ} (M : Finset (Fin n)) (hd : d = j.val+1)
    (honest : ∀ i, (u.next i).honest (Event.path k (b i.succ)) (Event.path k r) (d+4))
    (hl : l ≤ (namedB g u route d).card) :
    l ≤ ((Coins.Account.Colors.body u).stat route d M).marks -
      ((Coins.Account.Colors.body u).stat route d M).early := by
  refine Coins.Account.NamedLink.legAdmit (a := fun i => Event.path k (b i.succ))
    (w := Event.path k r) u M (by omega) honest ((namedB g u route d).map g) ?_ ?_
    (by rw [card_map]; exact hl)
  · intro i hi
    obtain ⟨t,_,rfl⟩ := mem_map.mp hi
    rw [show d+4 = j.val+5 by omega]
    exact h.rolesNot t
  · intro i hi
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp ht).2

/-- The same on every leg of a feasible carrier calendar, lanes supplied by `restore`. -/
theorem Holds.chainAdmit (h : Holds j s hj g k r b p) {c q v route d l : ℕ} {bs : List ℕ}
    {us : Atlas (Fin n)} {R : Paired.Ranks (Fin n)}
    {ch : Choose (Fin n)} {z : Coins.Account.Lanes n} {X : Coins.Account.Tracks n}
    {u : Coins.Account.Leg n} (M : Finset (Fin n))
    (dates : Coins.Account.calendar c bs)
    (e : possible ch route q v (fun i => Event.path k (b i.succ)) (Event.path k r) R bs us)
    (physical : ∀ i t,Reentry.Models (Event.path k (b i.succ)) (Event.path k r) t (X i t))
    (fin : ∀ i,(z i).honest (Event.path k (b i.succ)) (Event.path k r) 36)
    (mem : (d,u) ∈ bs.zip (Coins.Account.blocksOf route
      (Reentry.Partial.Flex.Wide.Repair.missing (fun i : Fin n => Event.path k (b i.succ))
        (Event.path k r) R) X z bs us))
    (hd : d = j.val+1) (hl : l ≤ (namedB g u route d).card) :
    l ≤ ((Coins.Account.Colors.body u).stat route d M).marks -
      ((Coins.Account.Colors.body u).stat route d M).early :=
  h.namedAdmit u M hd (Coins.Account.NamedLink.legsHonest dates e physical fin d u mem) hl

end Project
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three

open Short2755.Primary.RootGame.Alias29.Reentry
#print axioms Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.NamedLink.legsHonest
#print axioms Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.NamedLink.opsEq
#print axioms Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.NamedLink.sourceEq
#print axioms Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.NamedLink.legAdmit
#print axioms Ordinary2754.Triple.Repair.Lag.Physical.Three.Grant.Project.Holds.namedAdmit
#print axioms Ordinary2754.Triple.Repair.Lag.Physical.Three.Grant.Project.Holds.chainAdmit
