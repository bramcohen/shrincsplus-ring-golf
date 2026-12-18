import Uniform2754ChainRepairGapPartialCompress
import Alias29ContactsPairCarry
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ}
  {g : H → Status} {r : H → Choice} {w : Window} {m : Mask}

def projectedWindow (w : Window) (n a i : ℕ) (m : Mask) : Window :=
  let rem := min w.y (n-w.x-a)
  ⟨i,a-i,w.x,rem,if m.Nonempty then 2 else 0,w.tx,if rem=0 then 0 else w.ty⟩
def badgeFits (x t : ℕ) := (t=0 ∨ t=2) ∧ (x=0 → t=0)

structure Describes (b : ℕ) (g : H → Status) (w : Window) : Prop where
  reach : Limit4 b g
  k : (atAge b g 0).card = w.k
  x : (atAge b g 1).card = w.x
  y : (atAge b g 2).card = w.y
  z : (atAge b g 3).card ≤ w.z
  tx : coveredBy b g 1 w.tx
  ty : coveredBy b g 2 w.ty
  tz : coveredBy b g 3 w.tz
  capX : badgeFits w.x w.tx
  capY : badgeFits w.y w.ty
  capZ : badgeFits w.z w.tz
  size : w.k+w.x+w.y+w.z ≤ Fintype.card H

abbrev updated (b : ℕ) (g : H → Status) (r : H → Choice) := afterwards b g mark4 r
variable (f : Flow b u g r)
include f
theorem sameAge (j : H) : ageAt (b+1) (updated b g r j) = ageAt (b+1) (later b g r j) := by
  rw [f.age]; exact newAge (f.prior.1 j) (f.idle j) _
theorem updatedAge (i : ℕ) : atAge (b+1) (updated b g r) i = atAge (b+1) (later b g r) i := by
  ext j
  simp only [atAge,mem_filter,sameAge f]
theorem untouchedTag {a t : ℕ} (l : 0<a) (h : a<3) (p : coveredBy b g a t) :
    coveredBy (b+1) (updated b g r) (a+1) t := by
  intro j v
  rw [sameAge f] at v
  obtain ⟨s,d⟩ := (f.shift j a l h).mp v
  simp only [updated,afterwards,Status.after,d,if_true]
  exact p j s
theorem freshBadge (h : has r 4 ↔ m.Nonempty) :
    coveredBy (b+1) (updated b g r) 1 (if m.Nonempty then 2 else 0) := by
  intro j v
  rw [sameAge f] at v
  obtain ⟨s,d⟩ := (f.recent j).mp v
  simp only [updated,afterwards,Status.after,s,d,Bool.false_eq_true,if_false,badge]
  by_cases q : four r j
  · rw [if_pos (h.mp ⟨j,q.1⟩)]
    simp [premium,mark4,q,q.1,budget]
  simp [premium,mark4,q,budget];split_ifs <;> omega

theorem shiftWindow (h : has r 4 ↔ m.Nonempty) (t : Describes b g w) :
    Describes (b+1) (updated b g r)
      (projectedWindow w (Fintype.card H) (engaged r).card (stays r) m) := by
  let A := atAge (b+1) (later b g r) 3
  have sub : A ⊆ atAge b g 2 := by
    intro j v
    exact mem_filter.mpr ⟨mem_univ _,((f.shift j 2 (by decide) (by decide)).mp (mem_filter.mp v).2).1⟩
  have r0 := card_le_card sub
  have q : (engaged r).card + (atAge b g 1).card ≤ Fintype.card H := by
    have z := card_le_univ (atAge b g 1 ∪ engaged r)
    rw [card_union_of_disjoint (disjointOne f.paid)] at z;omega
  have p := f.released
  have v := t.x
  have s := t.y
  let rem := min w.y (Fintype.card H-w.x-(engaged r).card)
  have z : A.card ≤ rem := by
    have k : A.card ≤ Fintype.card H - (atAge b g 1).card - (engaged r).card := f.remain
    unfold rem;omega
  unfold projectedWindow
  refine ⟨keep4 t.reach f.unique f.idle,?_,?_,?_,?_,freshBadge f h,
    untouchedTag f (by decide) (by decide) t.tx,?_,?_,t.capX,?_,?_⟩
  · rw [updatedAge f];exact f.live
  · rw [updatedAge f];dsimp;omega
  · rw [updatedAge f,f.carry];exact t.x
  · rw [updatedAge f];exact z
  · change coveredBy _ _ _ (if rem=0 then 0 else w.ty)
    split
    · intro j lj
      rw [sameAge f] at lj
      have c : 0<A.card := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,lj⟩⟩
      omega
    exact untouchedTag f (by decide) (by decide) t.ty
  · unfold badgeFits
    dsimp
    split
    · rename_i a
      refine ⟨Or.inr rfl,fun e => ?_⟩
      have y := f.zeroTag h (by omega)
      simp [tagOf,a] at y
    simp
  · have k := t.capY.1
    unfold badgeFits;dsimp;split_ifs <;> omega
  dsimp;omega
#print axioms shiftWindow
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
