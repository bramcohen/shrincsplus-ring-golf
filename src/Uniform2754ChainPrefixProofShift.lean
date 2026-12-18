import Uniform2754ChainPrefixProofMark
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed
variable {b u : ℕ} {g : Fin n → Status} {w : Window} {r : Fin n → Choice}

def move (w : Window) (n a i t : ℕ) : Window :=
  let rem := min w.y (n-w.x-a)
  ⟨i,a-i,w.x,rem,t,w.tx,if rem=0 then 0 else w.ty⟩

abbrev updated (b : ℕ) (g : Fin n → Status) (r : Fin n → Choice) := afterwards b g best r
variable (f : Flow b u g r)
include f
theorem sameAge (j : (Fin n)) : ageAt (b+1) (updated b g r j) = ageAt (b+1) (later b g r j) := by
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

theorem freshBadge : coveredBy (b+1) (updated b g r) 1 (codeOf r) := by
  intro j v
  rw [sameAge f] at v
  obtain ⟨s,d⟩ := (f.recent j).mp v
  simp only [updated,afterwards,Status.after,s,d,Bool.false_eq_true,if_false,badge]
  exact bestCap _ _

theorem shiftWindow (t : Tracks b g w) :
    Tracks (b+1) (updated b g r)
      (move w (Fintype.card (Fin n)) (engaged r).card (stays r) (codeOf r)) := by
  let A := atAge (b+1) (later b g r) 3
  have sub : A ⊆ atAge b g 2 := by
    intro j v
    exact mem_filter.mpr ⟨mem_univ _,((f.shift j 2 (by decide) (by decide)).mp (mem_filter.mp v).2).1⟩
  have r0 := card_le_card sub
  have q : (engaged r).card + (atAge b g 1).card ≤ Fintype.card (Fin n) := by
    have z := card_le_univ (atAge b g 1 ∪ engaged r)
    rw [card_union_of_disjoint (disjointOne f.paid)] at z;omega
  have p := f.released
  have v := t.x
  have s := t.y
  let rem := min w.y (Fintype.card (Fin n)-w.x-(engaged r).card)
  have z : A.card ≤ rem := by
    have k : A.card ≤ Fintype.card (Fin n) - (atAge b g 1).card - (engaged r).card := f.remain
    unfold rem;omega
  unfold move
  refine ⟨carryBest t.reach f.unique f.idle,?_,?_,?_,?_,freshBadge f,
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
  · change codeOf r ≤ 2
    unfold codeOf;split_ifs <;> omega
  · have k := t.capY
    dsimp;split_ifs <;> omega
  dsimp;omega
#print axioms shiftWindow
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
