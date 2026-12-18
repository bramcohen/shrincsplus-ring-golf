import Alias29ContactsBuckets
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

variable {H : Type} [Fintype H] [DecidableEq H]

def stepGroup (b : ℕ) (g : H → Stage) (r : H → Run) (mark : H → Bool) (j : H) :=
  (g j).after b (r j) (mark j)
def moving (r : H → Run) := univ.filter (fun j => r j ≠ .dark)
def chosen (m : H → Bool) := univ.filter (fun j => m j)

structure Legal (b : ℕ) (g : H → Stage) (r : H → Run) (m : H → Bool) : Prop where
  dark : ∀ j, r j = .dark → (g j).live=false
  delay : ∀ j, (g j).age b=1 → r j = .dark
  single : (chosen m).card ≤ 1
  wide : ∀ j, m j=true → (r j).wide=true

namespace Legal
variable {b : ℕ} {g : H → Stage} {r : H → Run} {m : H → Bool}
  (l : Legal b g r m) (o : Overlay b g)
local notation "g'" => stepGroup b g r m
include o l

omit [DecidableEq H] in
theorem nextAge (j : H) :
    (g' j).past (b+1) ∧
    ((g' j).age (b+1)=0 ↔ ((r j).atSlot 3).live = true) ∧
    ((g' j).age (b+1)=1 ↔ r j ≠ .dark ∧ (g' j).live=false) ∧
    ((g' j).age (b+1)=2 ↔ (g j).age b=1) ∧
    ((g' j).age (b+1)=3 ↔ r j=.dark ∧ (g j).age b=2) ∧
    (3 ≤ (g' j).age (b+1) ↔ r j=.dark ∧ (g j).age b≠1) := by
  have h := o.past j
  unfold stepGroup Stage.after
  by_cases d : r j = .dark
  · have z := l.dark j d
    have a : (g j).age b ≠ 0 := mt (Stage.atZero h).mp (Bool.eq_false_iff.mp z)
    have p : (g j).past (b+1) := by
      cases e : g j <;> rw [e] at h <;> simp [Stage.past] at *; omega
    rw [if_pos d,Stage.shifted h z]
    simp [d,Run.atSlot,Event.live,p]
    omega
  have t : (g j).age b ≠ 1 := mt (l.delay j) d
  rw [if_neg d]
  cases h : ((r j).atSlot 3).live <;>
    simp [Stage.past,Stage.age,Stage.live,d] <;> exact t

theorem xSets : group (b+1) 1 g' = moving r \ centers g' ∧
    centers g' ⊆ moving r := by
  constructor
  · ext j
    simp only [group,moving,centers,mem_filter,mem_sdiff,mem_univ,true_and,
      (l.nextAge o j).2.2.1,Bool.not_eq_true]
  intro j hj
  have v := (mem_filter.mp hj).2
  have q := l.nextAge o j
  have a := q.2.1.mp ((Stage.atZero q.1).mpr v)
  simp only [moving,mem_filter,mem_univ,true_and]
  intro h;rw [h] at a;contradiction

theorem ySets : group (b+1) 2 g' = group b 1 g ∧
    marks (b+1) 2 g' = marks b 1 g := by
  have e : group (b+1) 2 g' = group b 1 g := by
    ext j
    simp [group,(l.nextAge o j).2.2.2.1]
  refine ⟨e,?_⟩
  rw [marks,marks,e]
  apply filter_congr
  intro j hj
  rw [stepGroup,Stage.after,if_pos (l.delay j (mem_filter.mp hj).2)]

theorem xMarks : marks (b+1) 1 g' = chosen m := by
  ext j
  simp only [marks,group,mem_filter,mem_univ,true_and,chosen,(l.nextAge o j).2.2.1]
  constructor
  · rintro ⟨⟨d,f⟩,z⟩
    rw [stepGroup,Stage.after,if_neg d] at z f
    split at z <;> simp_all [Stage.tagged]
  · intro h
    have a := l.wide j h
    have d : r j ≠ .dark := by intro e;rw [e] at a;contradiction
    have n : ((r j).atSlot 3).live=false := by
      cases e : r j <;> rw [e] at a <;> try contradiction
      simp only [Run.atSlot];split <;> rfl
    simp only [stepGroup,Stage.after,if_neg d,n,Bool.false_eq_true,if_false,Stage.live,Stage.tagged,h]
    simp [d]

theorem threeSets :
    group (b+1) 3 g' ⊆ group b 2 g ∧ marks (b+1) 3 g' ⊆ marks b 2 g := by
  have e : ∀ j ∈ group (b+1) 3 g', r j=.dark ∧ j ∈ group b 2 g := by
    intro j hj
    simpa [group] using (l.nextAge o j).2.2.2.2.1.mp (mem_filter.mp hj).2
  refine ⟨fun j hj => (e j hj).2,?_⟩
  intro j hj
  obtain ⟨a,t⟩ := mem_filter.mp hj
  rw [stepGroup,Stage.after,if_pos (e j a).1] at t
  exact mem_filter.mpr ⟨(e j a).2,t⟩


theorem candidates :
    ∃ A : Finset H, group (b+1) 3 g' ⊆ A ∧ (∀ j ∈ A, 3 ≤ (g' j).age (b+1)) ∧
    A.card = Fintype.card H - (moving r).card - (group b 1 g).card := by
  let A := (univ \ moving r) \ group b 1 g
  have k (j) : j ∈ A ↔ 3 ≤ (g' j).age (b+1) := by
    simp [A,moving,group,(l.nextAge o j).2.2.2.2.2]
  refine ⟨A,fun j h => (k j).mpr (le_of_eq (mem_filter.mp h).2.symm),
    fun j h => (k j).mp h,?_⟩
  have sub : group b 1 g ⊆ univ \ moving r := by
    intro j h
    simp [moving,l.delay j (mem_filter.mp h).2]
  unfold A
  rw [card_sdiff_of_subset sub,card_sdiff_of_subset (subset_univ _),card_univ]

theorem transition :
    ∃ next : Overlay (b+1) g',
      (group (b+1) 1 g').card = (moving r).card - (centers g').card ∧
      (group (b+1) 2 g').card = (group b 1 g).card ∧
      next.z.card = min (group b 2 g).card
        (Fintype.card H - (moving r).card - (group b 1 g).card) ∧
      (marks (b+1) 1 g').card = (chosen m).card ∧
      (marks (b+1) 2 g').card = (marks b 1 g).card ∧
      next.tag.card = min (marks b 2 g).card next.z.card := by
  obtain ⟨a,b'⟩ := l.xSets o
  obtain ⟨c,d⟩ := l.ySets o
  have e := l.xMarks o
  obtain ⟨f,h⟩ := l.threeSets o
  obtain ⟨A,sub,k,n⟩ := l.candidates o
  obtain ⟨Z,t,j,z⟩ := exists_subsuperset_card_eq sub
    (le_min (card_le_card f) (card_le_card sub)) (min_le_right _ _)
  have sub' : marks (b+1) 3 g' ⊆ Z := (filter_subset ..).trans t
  obtain ⟨D,v,u,w⟩ := exists_subsuperset_card_eq sub'
    (le_min (card_le_card h) (card_le_card sub')) (min_le_right _ _)
  let next : Overlay (b+1) g' := ⟨Z,D,fun i => (l.nextAge o i).1,t,
    fun i hi => k i (j hi),v,u,by rw [e];exact l.single,by rw [d];exact o.oneX,
    by rw [w];exact (min_le_left _ _).trans o.oneY⟩
  refine ⟨next,by rw [a,card_sdiff_of_subset b'],by rw [c],?_,by rw [e],by rw [d],w⟩
  exact z.trans (by rw [n])

end Legal
#print axioms Legal.transition
end Short2755.Primary.RootGame.Alias29.Reentry
