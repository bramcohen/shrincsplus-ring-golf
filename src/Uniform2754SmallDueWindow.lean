import Alias29ContactsPairForward
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 11500
variable {H : Type} [Fintype H] [DecidableEq H]
  {b u : ℕ} {g : H → Status} {w : Window}
namespace Duty
def fullStep (w : Window) (q a i hit : ℕ) : Window :=
  let rem := min w.y (q-w.x-a)
  ⟨i,a-i,w.x,rem,hit,w.tx,if rem=0 then 0 else w.ty⟩
def fullWithin (a t : ℕ) := t≤2 ∧ (a=0 → t=0)
structure FullFits (b : ℕ) (g : H → Status) (w : Window) : Prop where
  reach : Restrict b g
  k : (atAge b g 0).card = w.k
  x : (atAge b g 1).card = w.x
  y : (atAge b g 2).card = w.y
  z : (atAge b g 3).card ≤ w.z
  tx : coveredBy b g 1 w.tx
  ty : coveredBy b g 2 w.ty
  tz : coveredBy b g 3 w.tz
  capX : fullWithin w.x w.tx
  capY : fullWithin w.y w.ty
  capZ : fullWithin w.z w.tz
  size : w.k + w.x + w.y + w.z ≤ Fintype.card H


def clip (w : Window) : Window :=
  ⟨w.k,min 4 w.x,min 4 w.y,min 4 w.z,w.tx,w.ty,w.tz⟩

theorem clipped (h : FullFits b g w) : Fits b g (clip w) := by
  have aux (a t : ℕ) (p : fullWithin a t) : within (min 4 a) t := by
    unfold within fullWithin at *
    grind
  refine ⟨h.reach,h.k,by rw [h.x];rfl,by rw [h.y];rfl,min_le_min_left _ h.z,
    h.tx,h.ty,h.tz,aux _ _ h.capX,aux _ _ h.capY,aux _ _ h.capZ,?_⟩
  have := h.size
  simp only [clip]
  omega
end Duty
open Duty

namespace Flow
variable {r : H → Choice} {m : Mask} (f : Flow b u g r)
include f
theorem fullTransition (h : has r 4 ↔ m.Nonempty) (t : FullFits b g w) :
    FullFits (b+1) (later b g r)
      (fullStep w (Fintype.card H) (engaged r).card (stays r) (tagOf m r)) := by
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
  unfold fullStep
  refine ⟨persist f.prior f.unique f.idle,f.live,by dsimp;omega,?_,z,
    f.freshBound h,f.coveredShift (by decide) (by decide) t.tx,?_,?_,t.capX,?_,?_⟩
  · rw [f.carry];exact t.x
  · change coveredBy _ _ _ (if rem=0 then 0 else w.ty)
    split
    · intro j lj
      have c : 0<A.card := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,lj⟩⟩
      omega
    exact f.coveredShift (by decide) (by decide) t.ty
  · refine ⟨?_,fun e => f.zeroTag h (by dsimp at e;omega)⟩
    dsimp;unfold tagOf;split_ifs <;> omega
  · have m := t.capY.1
    unfold fullWithin;dsimp;split_ifs <;> omega
  dsimp;omega
end Flow
#print axioms Flow.fullTransition
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
